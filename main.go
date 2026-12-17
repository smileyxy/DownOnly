package main

import (
	"bufio"
	"bytes"
	"context"
	"embed"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log"
	"math/rand"
	"net"
	"net/http"
	"net/url"
	"os"
	"os/signal"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

//go:embed index.html
var indexHTML []byte

//go:embed icons
var iconsFS embed.FS

//go:embed vendor/chart.umd.js
var chartJS []byte

const dataDir = "data"

var logsDir = filepath.Join(dataDir, "logs")

var dateRegexp = regexp.MustCompile(`^\d{4}-\d{2}-\d{2}$`)

// 下载中断与安全校验哨兵错误（通过 context.WithCancelCause 传递精确中断原因）
var (
	errSlowSwitch     = errors.New("slow source switch")
	errUserStop       = errors.New("download stopped")
	errReadStall      = errors.New("下载流停滞超时")
	errRedirectUnsafe = errors.New("重定向目标地址不安全")
)

const (
	defaultReadStallTimeout = 30 * time.Second // 单次 Read 无数据超时，防黑洞连接永久阻塞
	stallUIThreshold        = 15               // 连续 N 秒 0 Mbps 且处于下载中，对外提示停滞
)

// URL 状态常量
const (
	statusNormal  = "normal"
	statusSlow    = "slow"
	statusFailed  = "failed"
	statusUnknown = "unknown"
)

// 失败类型常量，用于分层退避冷却与界面原因展示
const (
	failKindTransient = "transient"
	failKindRateLimit = "rate_limit"
	failKindForbidden = "forbidden"
	failKindNotFound  = "not_found"
	failKindPermanent = "permanent"
)

// httpStatusError 保留 HTTP 响应码与 Retry-After 供故障分级与退避计算
type httpStatusError struct {
	StatusCode int
	RetryAfter time.Duration
}

func (e *httpStatusError) Error() string {
	return fmt.Sprintf("HTTP %d", e.StatusCode)
}

// 容错、防风控与自动探活默认策略（包级 var 便于单元测试覆盖）
var (
	transientFailThreshold        = 3
	midStreamMinBytes      uint64 = 1 * 1024 * 1024 // 1 MB
	readStallTimeout              = defaultReadStallTimeout
	recoveryTickInterval          = 30 * time.Second
	minRecoveryWait               = 30 * time.Second
	urlAllowedFunc                = isAllowedURL

	transientBackoffs = []time.Duration{15 * time.Minute, 30 * time.Minute, 1 * time.Hour, 2 * time.Hour, 6 * time.Hour, 12 * time.Hour}
	rateLimitBackoffs = []time.Duration{30 * time.Minute, 1 * time.Hour, 2 * time.Hour, 6 * time.Hour, 12 * time.Hour}
	forbiddenBackoffs = []time.Duration{2 * time.Hour, 6 * time.Hour, 12 * time.Hour, 24 * time.Hour}
	notFoundBackoffs  = []time.Duration{6 * time.Hour, 12 * time.Hour, 24 * time.Hour}
	allDownBackoffs   = []time.Duration{5 * time.Minute, 10 * time.Minute, 20 * time.Minute, 30 * time.Minute}
)

// jitterDuration 对冷却时长施加 ±20% 随机抖动，避免同周期同步重试踩风控
func jitterDuration(d time.Duration) time.Duration {
	if d <= 0 {
		return 0
	}
	factor := 0.8 + rand.Float64()*0.4
	return time.Duration(float64(d) * factor)
}

// parseRetryAfter 解析 HTTP Retry-After 响应头（支持秒数或 HTTP-date），上限 24h
func parseRetryAfter(val string) time.Duration {
	val = strings.TrimSpace(val)
	if val == "" {
		return 0
	}
	if secs, err := strconv.Atoi(val); err == nil {
		if secs <= 0 {
			return 0
		}
		d := time.Duration(secs) * time.Second
		if d > 24*time.Hour {
			return 24 * time.Hour
		}
		return d
	}
	if t, err := http.ParseTime(val); err == nil {
		d := time.Until(t)
		if d <= 0 {
			return 0
		}
		if d > 24*time.Hour {
			return 24 * time.Hour
		}
		return d
	}
	return 0
}

// computeBackoff 按失败类型与退避档位计算带抖动冷却时长（遵守 Retry-After 且封顶 24h）
func computeBackoff(kind string, level int, retryAfter time.Duration) time.Duration {
	var table []time.Duration
	switch kind {
	case failKindRateLimit:
		table = rateLimitBackoffs
	case failKindForbidden:
		table = forbiddenBackoffs
	case failKindNotFound:
		table = notFoundBackoffs
	default:
		table = transientBackoffs
	}
	if level < 0 {
		level = 0
	}
	if level >= len(table) {
		level = len(table) - 1
	}
	d := table[level]
	if retryAfter > d {
		d = retryAfter
	}
	if d > 24*time.Hour {
		d = 24 * time.Hour
	}
	res := jitterDuration(d)
	if retryAfter > 0 && res < retryAfter {
		res = retryAfter
	}
	if res > 24*time.Hour {
		res = 24 * time.Hour
	}
	return res
}

// 私有/保留地址 CIDR（预解析，避免运行时重复计算）
var (
	cidr10         = mustParseCIDR("10.0.0.0/8")
	cidr172        = mustParseCIDR("172.16.0.0/12")
	cidr192        = mustParseCIDR("192.168.0.0/16")
	cidr127        = mustParseCIDR("127.0.0.0/8")
	cidr169        = mustParseCIDR("169.254.0.0/16")
	cidrV6Loopback = mustParseCIDR("::1/128")
	cidrV6Private  = mustParseCIDR("fc00::/7")
	cidrV6Link     = mustParseCIDR("fe80::/10")
	privateCIDRs   = []*net.IPNet{cidr10, cidr172, cidr192, cidr127, cidr169, cidrV6Loopback, cidrV6Private, cidrV6Link}
)

func mustParseCIDR(s string) *net.IPNet {
	_, n, err := net.ParseCIDR(s)
	if err != nil { panic("invalid CIDR: " + s) }
	return n
}

// --- 数据结构 ---

// URLEntry 单个下载源条目，Status 随运行时与测试结果流转
//   normal  正常，一等候选
//   slow    运行中判定为低速，永久绕过（不参与慢切换候选），仅可被失败覆盖或手动/跨日恢复
//   failed  暂不可用，按退避阶梯自动探活恢复（PermanentFail 为 true 时跳过自动探活）
//   unknown 新增/导入未测，等同 normal 参与选源
type URLEntry struct {
	URL           string `json:"url"`
	Status        string `json:"status"`
	Attempts      int    `json:"attempts"`
	FailCount     int    `json:"fail_count,omitempty"`
	BackoffLevel  int    `json:"backoff_level,omitempty"`
	FailKind      string `json:"fail_kind,omitempty"`
	LastError     string `json:"last_error,omitempty"`
	NextRetryAt   int64  `json:"next_retry_at,omitempty"`
	AvoidUntil    int64  `json:"avoid_until,omitempty"`
	PermanentFail bool   `json:"permanent_fail,omitempty"`
}

// Config 应用配置，持久化至 config.json
type Config struct {
	SpeedLimitMbps       int        `json:"speed_limit_mbps"`
	MinSpeedMbps         int        `json:"min_speed_mbps"`          // 最低速率，0=关闭慢速切换
	SlowSwitchThreshold  int        `json:"slow_switch_threshold"`   // 低速秒数占比阈值 10-90，默认 60
	SlowSwitchMaxAttempts int       `json:"slow_switch_max_attempts"` // 慢切换最大尝试次数，默认 3
	DailyQuotaMinGB      int        `json:"daily_quota_min_gb"`
	DailyQuotaMaxGB      int        `json:"daily_quota_max_gb"`
	ScheduleStart        string     `json:"schedule_start"`
	ScheduleEnd          string     `json:"schedule_end"`
	SleepMinMinutes      int        `json:"sleep_min_minutes"`
	SleepMaxMinutes      int        `json:"sleep_max_minutes"`
	SleepDisabled        bool       `json:"sleep_disabled"`
	URLs                 []URLEntry `json:"urls"`
	AllowPublicAccess    bool       `json:"allow_public_access"`
}

// UnmarshalJSON 兼容旧版 block_public_access 字段与旧版 urls([]string) 格式
func (c *Config) UnmarshalJSON(data []byte) error {
	type Alias Config
	aux := &struct {
		BlockPublicAccess *bool     `json:"block_public_access"`
		URLs              []json.RawMessage `json:"urls"`
		*Alias
	}{Alias: (*Alias)(c)}
	if err := json.Unmarshal(data, aux); err != nil { return err }
	if aux.BlockPublicAccess != nil && !*aux.BlockPublicAccess { c.AllowPublicAccess = true }
	// urls 可能是旧版 []string 或新版 []URLEntry，逐个探测
	if aux.URLs != nil {
		entries := make([]URLEntry, 0, len(aux.URLs))
		for _, raw := range aux.URLs {
			var s string
			if json.Unmarshal(raw, &s) == nil {
				entries = append(entries, URLEntry{URL: s, Status: statusUnknown})
				continue
			}
			var e URLEntry
			if json.Unmarshal(raw, &e) == nil { entries = append(entries, e) }
		}
		c.URLs = entries
	}
	return nil
}

// Stats 流量统计，持久化至 stats.json
type Stats struct {
	Daily        map[string]uint64 `json:"daily"`
	TodayBytes   uint64            `json:"today_bytes"`
	TodayDate    string            `json:"today_date"`
	TodayQuotaGB int               `json:"today_quota_gb"`
	Enabled      bool              `json:"enabled"`
}

// LogEntry 单条日志记录
type LogEntry struct {
	Time string `json:"time"`
	Msg  string `json:"msg"`
}

// App 应用核心结构体，管理配置、统计、日志及下载生命周期
type App struct {
	mu sync.Mutex

	config Config
	stats  Stats

	todayLogs     []LogEntry
	todayLogsDate string

	status       string
	speedMbps    float64
	speedHistory []float64
	startedAt    time.Time

	isRunning         atomic.Bool
	shouldStop        atomic.Bool
	bytesThisSecond   atomic.Uint64
	bytesAccumulator  atomic.Uint64
	currentSpeedLimit atomic.Int64

	// 慢速切换相关（mu 保护，除 shouldSwitch 为 atomic 供 doDownload 高频检测）
	currentURL            string
	currentURLStart       time.Time
	shouldSwitch          atomic.Bool // 判定器置位 → doDownload 中断切源
	sessionSlowTriggered  bool         // 本次下载期间是否触发过慢判定
	noCandidateNotified   bool         // 无候选日志去重

	// 持久化去重快照（mu 保护）：序列化结果与上次落盘一致时跳过写盘，消除无效写放大
	configSaved []byte
	statsSaved  []byte

	// 当日日志文件（mu 保护）：JSONL 追加写，惰性打开，日期切换/退出时关闭
	logFile *os.File
	logBuf  *bufio.Writer
	logEnc  *json.Encoder

	// 下载进度日志聚合（mu 保护）：同源连续完成的"下载完成"合并输出，避免高频小文件刷屏
	progress struct {
		url       string
		count     int
		bytes     uint64
		lastFlush time.Time
	}

	lastDNSSkipLog time.Time // "暂时无法解析域名"日志限频（mu 保护）
	lastLogFileErr time.Time // 日志文件错误限频（mu 保护）

	// 进行中下载的取消控制（mu 保护）
	downloadCancel   context.CancelCauseFunc
	readStallTimeout time.Duration // 读空闲超时；0 时回退包级 readStallTimeout / defaultReadStallTimeout

	// 选源防连击与事件唤醒状态（除通道外均由 mu 保护）
	lastPickedURL  string
	lastPickedHost string
	shuffleBagUsed map[string]bool
	probingURLs    map[string]bool
	recoveryWakeCh chan struct{}
	sleepWakeCh    chan struct{}
}

// signalRecoveryWake 非阻塞通知等待恢复循环立即重新评估（recoveryWakeCh 未初始化时安全跳过）
func (app *App) signalRecoveryWake() {
	if app.recoveryWakeCh == nil {
		return
	}
	select {
	case app.recoveryWakeCh <- struct{}{}:
	default:
	}
}

// signalSleepWake 非阻塞唤醒休眠等待（sleepWakeCh 未初始化时安全跳过）
func (app *App) signalSleepWake() {
	if app.sleepWakeCh == nil {
		return
	}
	select {
	case app.sleepWakeCh <- struct{}{}:
	default:
	}
}

// stallTimeout 返回生效的读空闲超时时长
func (app *App) stallTimeout() time.Duration {
	if app.readStallTimeout > 0 {
		return app.readStallTimeout
	}
	if readStallTimeout > 0 {
		return readStallTimeout
	}
	return defaultReadStallTimeout
}

// cancelDownloadLocked 立即中断正在进行的下载请求（调用方须持有 app.mu）
func (app *App) cancelDownloadLocked(cause error) {
	if app.downloadCancel != nil {
		app.downloadCancel(cause)
	}
}

// isStalledLocked 判断是否处于“下载中但连续 stallUIThreshold 秒零速率”的停滞态（调用方须持有 app.mu）
func (app *App) isStalledLocked() bool {
	if !app.isRunning.Load() || app.status != "running" || app.currentURL == "" {
		return false
	}
	if len(app.speedHistory) < stallUIThreshold {
		return false
	}
	tail := app.speedHistory[len(app.speedHistory)-stallUIThreshold:]
	for _, v := range tail {
		if v != 0 { // >0 表示有流量，<0 为空闲哨兵（非连续下载态）
			return false
		}
	}
	return true
}

// resetEntryHealth 将 URL 条目状态重置为指定健康态并清理全部失败/冷却/避让元数据
func (app *App) resetEntryHealth(e *URLEntry, newStatus string, resetAttempts bool) {
	if e == nil {
		return
	}
	e.Status = newStatus
	if resetAttempts {
		e.Attempts = 0
	}
	e.FailCount = 0
	e.BackoffLevel = 0
	e.FailKind = ""
	e.LastError = ""
	e.NextRetryAt = 0
	e.AvoidUntil = 0
	e.PermanentFail = false
}

// --- 持久化：配置 ---

// defaultConfig 返回出厂默认配置
func defaultConfig() Config {
	return Config{
		SpeedLimitMbps: 5, MinSpeedMbps: 0, SlowSwitchThreshold: 60, SlowSwitchMaxAttempts: 3,
		DailyQuotaMinGB: 150, DailyQuotaMaxGB: 200,
		ScheduleStart: "00:00", ScheduleEnd: "23:59",
		SleepMinMinutes: 10, SleepMaxMinutes: 20,
		AllowPublicAccess: false,
		URLs: []URLEntry{{URL: "http://updates-http.cdn-apple.com/2019WinterFCS/fullrestores/041-39257/32129B6C-292C-11E9-9E72-4511412B0A59/iPhone_4.7_12.1.4_16D57_Restore.ipsw", Status: statusUnknown}},
	}
}

// backupCorruptFile 把无法解析的持久化文件改名备份，避免回退默认值后被覆盖写盘丢失用户数据
func backupCorruptFile(path string) {
	bak := path + ".corrupt-" + time.Now().Format("20060102-150405")
	if err := os.Rename(path, bak); err != nil {
		log.Printf("损坏文件备份失败: %v", err)
		return
	}
	log.Printf("已备份损坏文件: %s", bak)
}

// loadConfig 从 config.json 加载配置，文件不存在或损坏时使用默认值（损坏文件先备份）
func (app *App) loadConfig() {
	data, err := os.ReadFile(filepath.Join(dataDir, "config.json"))
	if err == nil {
		if err := json.Unmarshal(data, &app.config); err != nil {
			log.Printf("配置文件解析失败: %v", err)
			backupCorruptFile(filepath.Join(dataDir, "config.json"))
		} else {
			app.fixConfig()
			// 快照对齐磁盘内容：配置未变时后续 saveConfig 全部跳过（fixConfig 有修正时下次写盘顺带归一化）
			app.configSaved = append(app.configSaved[:0], data...)
			return
		}
	}
	app.config = defaultConfig()
	app.fixConfig()
	app.saveConfig()
}

// fixConfig 修正非法配置值并同步速率限制到原子变量
func (app *App) fixConfig() {
	if app.config.SpeedLimitMbps <= 0 { app.config.SpeedLimitMbps = 5 }
	if app.config.MinSpeedMbps < 0 { app.config.MinSpeedMbps = 0 }
	if app.config.MinSpeedMbps > app.config.SpeedLimitMbps { app.config.MinSpeedMbps = app.config.SpeedLimitMbps }
	if app.config.SlowSwitchThreshold < 10 { app.config.SlowSwitchThreshold = 60 }
	if app.config.SlowSwitchThreshold > 90 { app.config.SlowSwitchThreshold = 90 }
	if app.config.SlowSwitchMaxAttempts <= 0 { app.config.SlowSwitchMaxAttempts = 3 }
	if app.config.DailyQuotaMinGB <= 0 { app.config.DailyQuotaMinGB = 150 }
	if app.config.DailyQuotaMaxGB <= 0 { app.config.DailyQuotaMaxGB = 200 }
	if app.config.DailyQuotaMaxGB < app.config.DailyQuotaMinGB { app.config.DailyQuotaMaxGB = app.config.DailyQuotaMinGB }
	// sleep 区间允许 0（连续下载），仅修正负值；validateConfig 已保证 min<=max
	if app.config.SleepMinMinutes < 0 { app.config.SleepMinMinutes = 10 }
	if app.config.SleepMaxMinutes < 0 { app.config.SleepMaxMinutes = 20 }
	if app.config.SleepMaxMinutes < app.config.SleepMinMinutes { app.config.SleepMaxMinutes = app.config.SleepMinMinutes }
	// 时间字段兜底：被污染/手改的 config.json 可能带空串或非法时间，
	// 修复到合法值保证 GET /api/config 返回的配置能通过 POST 自身校验（回环自洽），
	// 否则前端整体回传配置（如添加地址）会被 400 拒绝
	if !validateTimeStr(app.config.ScheduleStart) { app.config.ScheduleStart = "00:00" }
	if !validateTimeStr(app.config.ScheduleEnd) { app.config.ScheduleEnd = "23:59" }
	if app.config.ScheduleStart == app.config.ScheduleEnd {
		app.config.ScheduleStart, app.config.ScheduleEnd = "00:00", "23:59"
	}
	for i := range app.config.URLs {
		if app.config.URLs[i].URL == "" { continue }
		s := app.config.URLs[i].Status
		if s != statusNormal && s != statusSlow && s != statusFailed && s != statusUnknown {
			app.config.URLs[i].Status = statusUnknown
		}
		if app.config.URLs[i].Attempts < 0 { app.config.URLs[i].Attempts = 0 }
		if app.config.URLs[i].FailCount < 0 { app.config.URLs[i].FailCount = 0 }
		if app.config.URLs[i].BackoffLevel < 0 { app.config.URLs[i].BackoffLevel = 0 }
		if app.config.URLs[i].NextRetryAt < 0 { app.config.URLs[i].NextRetryAt = 0 }
		if app.config.URLs[i].AvoidUntil < 0 { app.config.URLs[i].AvoidUntil = 0 }
	}
	app.currentSpeedLimit.Store(int64(app.config.SpeedLimitMbps))
}

// validateTimeStr 校验 HH:MM 格式时间字符串
func validateTimeStr(s string) bool {
	parts := strings.Split(s, ":")
	if len(parts) != 2 { return false }
	h, err := strconv.Atoi(parts[0])
	if err != nil || h < 0 || h > 23 { return false }
	m, err := strconv.Atoi(parts[1])
	if err != nil || m < 0 || m > 59 { return false }
	return true
}

// validateConfig 校验完整配置合法性
func validateConfig(cfg Config) error {
	if cfg.SpeedLimitMbps < 1 || cfg.SpeedLimitMbps > 1000 {
		return fmt.Errorf("速率限制须在 1~1000 Mbps 之间")
	}
	if cfg.MinSpeedMbps < 0 || cfg.MinSpeedMbps > cfg.SpeedLimitMbps {
		return fmt.Errorf("最低速率须在 0 至速率限制之间")
	}
	if cfg.SlowSwitchThreshold < 10 || cfg.SlowSwitchThreshold > 90 {
		return fmt.Errorf("慢速切换阈值须在 10%%~90%% 之间")
	}
	if cfg.SlowSwitchMaxAttempts < 1 || cfg.SlowSwitchMaxAttempts > 99 {
		return fmt.Errorf("慢速切换最大尝试次数须在 1~99 之间")
	}
	if cfg.DailyQuotaMinGB < 1 || cfg.DailyQuotaMinGB > 99999 {
		return fmt.Errorf("每日限额最小值须在 1~99999 GB 之间")
	}
	if cfg.DailyQuotaMaxGB < cfg.DailyQuotaMinGB || cfg.DailyQuotaMaxGB > 99999 {
		return fmt.Errorf("每日限额最大值须大于等于最小值且不超过 99999 GB")
	}
	if !validateTimeStr(cfg.ScheduleStart) {
		return fmt.Errorf("运行开始时间格式不正确，请使用 HH:MM 格式")
	}
	if !validateTimeStr(cfg.ScheduleEnd) {
		return fmt.Errorf("运行结束时间格式不正确，请使用 HH:MM 格式")
	}
	if parseTimeStr(cfg.ScheduleStart) == parseTimeStr(cfg.ScheduleEnd) {
		return fmt.Errorf("运行开始时间与结束时间不能相同")
	}
	if !cfg.SleepDisabled {
		if cfg.SleepMinMinutes < 0 || cfg.SleepMinMinutes > 1440 {
			return fmt.Errorf("休息间隔最小值须在 0~1440 分钟之间")
		}
		if cfg.SleepMaxMinutes < cfg.SleepMinMinutes || cfg.SleepMaxMinutes > 1440 {
			return fmt.Errorf("休息间隔最大值须大于等于最小值且不超过 1440 分钟")
		}
	}
	return nil
}

// writeFileAtomic 先写同目录临时文件再替换，避免断电/磁盘满导致目标文件截断损坏
func writeFileAtomic(path string, data []byte, perm os.FileMode) error {
	tmp, err := os.CreateTemp(filepath.Dir(path), "."+filepath.Base(path)+".tmp-*")
	if err != nil { return err }
	name := tmp.Name()
	if _, err := tmp.Write(data); err != nil { tmp.Close(); os.Remove(name); return err }
	if err := tmp.Close(); err != nil { os.Remove(name); return err }
	if err := os.Chmod(name, perm); err != nil { os.Remove(name); return err }
	if err := os.Rename(name, path); err != nil { os.Remove(name); return err }
	return nil
}

// saveConfig 持久化配置到 config.json；序列化结果与上次落盘一致时直接跳过，
// 消除下载热循环中"状态未变也重写"的无效写盘（issue #13 主因之一）
func (app *App) saveConfig() {
	data, err := json.MarshalIndent(app.config, "", "  ")
	if err != nil { log.Printf("配置序列化失败: %v", err); return }
	if bytes.Equal(data, app.configSaved) { return }
	if err := writeFileAtomic(filepath.Join(dataDir, "config.json"), data, 0600); err != nil {
		log.Printf("配置文件写入失败: %v", err); return
	}
	app.configSaved = append(app.configSaved[:0], data...)
}

// --- 持久化：流量统计 ---

// loadStats 从 stats.json 加载流量统计，文件损坏时备份后重置
func (app *App) loadStats() {
	data, err := os.ReadFile(filepath.Join(dataDir, "stats.json"))
	if err == nil {
		if err := json.Unmarshal(data, &app.stats); err != nil {
			log.Printf("统计数据解析失败: %v", err)
			backupCorruptFile(filepath.Join(dataDir, "stats.json"))
		} else {
			if app.stats.Daily == nil { app.stats.Daily = make(map[string]uint64) }
			app.statsSaved = append(app.statsSaved[:0], data...) // 快照对齐磁盘内容
			return
		}
	}
	app.stats = Stats{Daily: make(map[string]uint64), TodayDate: time.Now().Format("2006-01-02")}
}

// saveStats 持久化流量统计到 stats.json；内容与上次落盘一致时直接跳过
func (app *App) saveStats() {
	data, err := json.MarshalIndent(app.stats, "", "  ")
	if err != nil { log.Printf("统计序列化失败: %v", err); return }
	if bytes.Equal(data, app.statsSaved) { return }
	if err := writeFileAtomic(filepath.Join(dataDir, "stats.json"), data, 0600); err != nil {
		log.Printf("统计文件写入失败: %v", err); return
	}
	app.statsSaved = append(app.statsSaved[:0], data...)
}

// --- 持久化：按天日志（JSONL 追加写） ---

const (
	logCap         = 1000        // 内存中保留的日志条数上限
	progressWindow = time.Minute // 下载进度日志聚合窗口
)

// logFilePath 返回指定日期的日志文件路径（JSONL 追加格式）
func logFilePath(date string) string {
	return filepath.Join(logsDir, "log-"+date+".jsonl")
}

// legacyLogFilePath 旧版整文件 JSON 格式的日志文件路径（仅兼容读取）
func legacyLogFilePath(date string) string {
	return filepath.Join(logsDir, "log-"+date+".json")
}

// logDateOf 从日志文件名提取日期，兼容新版 .jsonl 与旧版 .json
func logDateOf(name string) (string, bool) {
	for _, suffix := range []string{".jsonl", ".json"} {
		if strings.HasPrefix(name, "log-") && strings.HasSuffix(name, suffix) {
			return strings.TrimSuffix(strings.TrimPrefix(name, "log-"), suffix), true
		}
	}
	return "", false
}

// loadLogsFromFile 从指定日期的日志文件加载条目：优先 JSONL 追加格式（坏行仅跳过该行），
// 兼容旧版整文件 JSON；返回最近 logCap 条。
func loadLogsFromFile(date string) []LogEntry {
	if data, err := os.ReadFile(logFilePath(date)); err == nil {
		var entries []LogEntry
		for _, line := range bytes.Split(data, []byte{'\n'}) {
			var e LogEntry
			if json.Unmarshal(line, &e) == nil && e.Time != "" {
				entries = append(entries, e)
			}
		}
		if len(entries) > logCap { return entries[len(entries)-logCap:] }
		return entries
	}
	data, err := os.ReadFile(legacyLogFilePath(date))
	if err != nil { return nil }
	var result struct{ Entries []LogEntry `json:"entries"` }
	if err := json.Unmarshal(data, &result); err != nil {
		log.Printf("日志文件 %s 解析失败: %v", date, err)
		return nil
	}
	if len(result.Entries) > logCap { return result.Entries[len(result.Entries)-logCap:] }
	return result.Entries
}

// addLog 追加日志条目到内存并直写当日 JSONL 文件（经 bufio 缓冲，由 autoSaver
// 定期刷盘，崩溃最多丢缓冲内几条）。超出上限时淘汰最早的记录；
// 事件日志会先冲掉聚合中的下载进度，保持时序。
func (app *App) addLog(msg string) {
	if app.progress.count > 0 { app.flushProgress() }
	e := LogEntry{Time: time.Now().Format("15:04:05"), Msg: msg}
	app.todayLogs = append(app.todayLogs, e)
	if len(app.todayLogs) > logCap {
		app.todayLogs = app.todayLogs[len(app.todayLogs)-logCap:]
	}
	if app.logEnc == nil { app.openLogFile() }
	if app.logEnc != nil {
		if err := app.logEnc.Encode(e); err != nil {
			// 写入失败（如磁盘满，bufio 错误为粘性）：丢弃句柄，下次 addLog 重开重试，
			// 否则当天文件日志会静默失效；失败条目仅保留在内存
			app.logFileErr("日志写入失败", err)
			app.dropLogFile()
		}
	}
}

// openLogFile 惰性打开当日日志文件（追加模式）；打开失败仅保留内存日志
func (app *App) openLogFile() {
	f, err := os.OpenFile(logFilePath(app.todayLogsDate), os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0600)
	if err != nil {
		app.logFileErr("日志文件打开失败", err)
		return
	}
	app.logFile = f
	app.logBuf = bufio.NewWriter(f)
	app.logEnc = json.NewEncoder(app.logBuf)
}

// logFileErr 日志文件错误限频记录（每分钟至多一条），避免磁盘故障时随 addLog 高频刷屏
func (app *App) logFileErr(prefix string, err error) {
	if time.Since(app.lastLogFileErr) > time.Minute {
		app.lastLogFileErr = time.Now()
		log.Printf("%s: %v", prefix, err)
	}
}

// flushLogs 把缓冲中的日志条目刷入文件；失败则丢弃句柄，下次 addLog 重开重试
func (app *App) flushLogs() {
	if app.logBuf == nil { return }
	if err := app.logBuf.Flush(); err != nil {
		app.logFileErr("日志刷盘失败", err)
		app.dropLogFile()
	}
}

// dropLogFile 丢弃当前日志文件句柄（写入失败时使用），下次 addLog 重新打开
func (app *App) dropLogFile() {
	if app.logFile != nil { app.logFile.Close() }
	app.logFile, app.logBuf, app.logEnc = nil, nil, nil
}

// closeLogFile 冲缓冲并关闭当前日志文件（日期切换/退出时调用，下次 addLog 重新打开）
func (app *App) closeLogFile() {
	if app.logFile == nil { return }
	app.flushLogs()
	app.dropLogFile()
}

// migrateLegacyTodayLog 把旧版整文件格式的当日日志一次性迁移为 JSONL 后删除旧文件。
// 历史日期的旧文件保留只读，由 loadLogsFromFile 兼容读取、cleanOldLogs 统一清理。
func (app *App) migrateLegacyTodayLog() {
	data, err := os.ReadFile(legacyLogFilePath(app.todayLogsDate))
	if err != nil { return }
	var result struct{ Entries []LogEntry `json:"entries"` }
	if json.Unmarshal(data, &result) != nil || len(result.Entries) == 0 { return }
	if cur, err := os.ReadFile(logFilePath(app.todayLogsDate)); err == nil && len(cur) > 0 {
		return // 新格式已有内容，避免重复导入
	}
	app.openLogFile()
	if app.logEnc == nil { return }
	ok := true
	for _, e := range result.Entries {
		if app.logEnc.Encode(e) != nil { ok = false; break }
	}
	app.closeLogFile()
	if ok {
		os.Remove(legacyLogFilePath(app.todayLogsDate))
	} else {
		// 迁移不完整：丢弃半成品，保留旧文件下次启动重试
		os.Remove(logFilePath(app.todayLogsDate))
		log.Printf("日志迁移失败，已保留旧格式文件")
	}
}

// logDownloadStart 记录下载开始：同源连续轮次不重复记录（进度由 addProgress 聚合）
func (app *App) logDownloadStart(u string) {
	if app.progress.url == u && app.progress.count > 0 { return }
	app.flushProgress()
	app.progress.url = u
	app.addLog("开始下载: " + u)
}

// addProgress 聚合同源连续完成的下载，窗口期满输出一条合并日志，
// 避免高频小文件场景每秒产生"开始下载/下载完成"刷屏
func (app *App) addProgress(u string, n uint64) {
	if app.progress.url != u {
		app.flushProgress()
		app.progress.url = u
	}
	app.progress.count++
	app.progress.bytes += n
	if time.Since(app.progress.lastFlush) >= progressWindow { app.flushProgress() }
}

// flushProgress 立即输出当前聚合窗口的下载完成情况
func (app *App) flushProgress() {
	p := &app.progress
	p.lastFlush = time.Now()
	if p.count == 0 { return }
	count, total := p.count, p.bytes
	p.count, p.bytes = 0, 0
	if count == 1 {
		app.addLog(fmt.Sprintf("下载完成: %s", formatBytes(total)))
	} else {
		app.addLog(fmt.Sprintf("下载完成: %s × %d 次", formatBytes(total), count))
	}
}

// getLogDates 获取所有可用日志日期，按降序排列
func (app *App) getLogDates() []string {
	dateSet := make(map[string]bool)
	dateSet[app.todayLogsDate] = true
	files, err := os.ReadDir(logsDir)
	if err == nil {
		for _, f := range files {
			if date, ok := logDateOf(f.Name()); ok { dateSet[date] = true }
		}
	}
	dates := make([]string, 0, len(dateSet))
	for d := range dateSet { dates = append(dates, d) }
	sort.Sort(sort.Reverse(sort.StringSlice(dates)))
	return dates
}

// cleanOldLogs 清理超过 7 天的历史日志文件
func (app *App) cleanOldLogs() {
	cutoff := time.Now().AddDate(0, 0, -7).Format("2006-01-02")
	files, err := os.ReadDir(logsDir)
	if err == nil {
		for _, f := range files {
			if date, ok := logDateOf(f.Name()); ok && date < cutoff {
				os.Remove(filepath.Join(logsDir, f.Name()))
				app.addLog("已清理过期日志: " + date)
			}
		}
	}
}

// --- 随机额度 ---

// rollTodayQuota 在 [min, max] 范围内随机生成今日流量限额
func (app *App) rollTodayQuota() {
	min := app.config.DailyQuotaMinGB
	max := app.config.DailyQuotaMaxGB
	if max <= min { app.stats.TodayQuotaGB = min } else {
		app.stats.TodayQuotaGB = rand.Intn(max-min+1) + min
	}
	app.addLog(fmt.Sprintf("今日流量限额已生成: %d GB", app.stats.TodayQuotaGB))
}

// --- 日期与调度 ---

// checkDateChange 日期变更时重置计数器、归档昨日数据、清理过期日志和统计
func (app *App) checkDateChange() {
	today := time.Now().Format("2006-01-02")
	if app.stats.TodayDate == today { return }
	app.closeLogFile() // 昨日条目已逐条追加，冲缓冲关闭，下次 addLog 打开新日期文件
	if app.stats.TodayDate != "" && app.stats.TodayBytes > 0 {
		app.stats.Daily[app.stats.TodayDate] = app.stats.TodayBytes
	}
	app.stats.TodayBytes = 0
	app.stats.TodayDate = today
	app.todayLogs = []LogEntry{}
	app.todayLogsDate = today
	app.addLog("日期更新，流量计数器已重置")
	app.rollTodayQuota()
	app.cleanOldLogs()
	thisYear := time.Now().Format("2006")
	for k := range app.stats.Daily {
		if !strings.HasPrefix(k, thisYear) { delete(app.stats.Daily, k) }
	}
	// 日期变更：全量重置所有源的慢切换计数器，并释放非永久失败的低速源重新评估
	for i := range app.config.URLs {
		app.config.URLs[i].Attempts = 0
		if app.config.URLs[i].Status == statusSlow && !app.config.URLs[i].PermanentFail {
			app.config.URLs[i].Status = statusUnknown
			app.config.URLs[i].AvoidUntil = 0
		}
	}
	app.saveConfig()
}

// parseTimeStr 将 HH:MM 解析为自午夜起的分钟数
func parseTimeStr(s string) int {
	parts := strings.Split(s, ":")
	if len(parts) != 2 { return 0 }
	h, _ := strconv.Atoi(parts[0])
	m, _ := strconv.Atoi(parts[1])
	return h*60 + m
}

// isInSchedule 判断当前时间是否在配置的运行时段内，支持跨午夜
func (app *App) isInSchedule() bool {
	nowMin := time.Now().Hour()*60 + time.Now().Minute()
	start := parseTimeStr(app.config.ScheduleStart)
	end := parseTimeStr(app.config.ScheduleEnd)
	if start <= end { return nowMin >= start && nowMin <= end }
	return nowMin >= start || nowMin <= end
}

// isQuotaReached 判断今日流量是否已达限额
func (app *App) isQuotaReached() bool {
	if app.stats.TodayQuotaGB <= 0 { return false }
	return app.stats.TodayBytes >= uint64(app.stats.TodayQuotaGB)*1_000_000_000
}

// sleepWithCheck 可中断的休眠，监听 stop 与 sleepWakeCh 事件即时唤醒，至多每 1 秒兜底复检一次
func (app *App) sleepWithCheck(seconds int) {
	if seconds <= 0 || !app.isRunning.Load() {
		return
	}
	select {
	case <-app.sleepWakeCh:
	default:
	}
	if !app.isRunning.Load() {
		return
	}
	deadline := time.Now().Add(time.Duration(seconds) * time.Second)
	ticker := time.NewTicker(time.Second)
	defer ticker.Stop()
	for {
		if !app.isRunning.Load() || time.Now().After(deadline) {
			return
		}
		select {
		case <-ticker.C:
		case <-app.sleepWakeCh:
			return
		}
	}
}

// --- 下载引擎 ---

// userAgents 轮换使用的现代浏览器 User-Agent 列表
var userAgents = []string{
	"Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/134.0.0.0 Safari/537.36",
	"Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/135.0.0.0 Safari/537.36",
	"Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:136.0) Gecko/20100101 Firefox/136.0",
	"Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/134.0.0.0 Safari/537.36",
	"Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/134.0.0.0 Safari/537.36 Edg/134.0.0.0",
}

// downloadTransport 全局复用：http.Transport 持有的空闲连接随其自身生命周期管理，
// 每次下载新建 Transport 会导致连接与 readLoop/writeLoop goroutine 累积泄漏
// （修复前实测：高频小文件场景 100 秒内泄漏 239 对 goroutine，内存涨至 173 MB）。
var downloadTransport = &http.Transport{
	DialContext:           (&net.Dialer{Timeout: 30 * time.Second, KeepAlive: 30 * time.Second}).DialContext,
	TLSHandshakeTimeout:   10 * time.Second,
	ResponseHeaderTimeout: 30 * time.Second,
	IdleConnTimeout:       90 * time.Second,
	MaxIdleConns:          8,
	MaxIdleConnsPerHost:   2,
}

// redirectSSRFCheck 在每次 HTTP 重定向前校验目标 URL 安全性，防止经 302 跳转至内网/环回地址
func redirectSSRFCheck(req *http.Request, via []*http.Request) error {
	if len(via) >= 10 {
		return errors.New("重定向次数过多")
	}
	allowed, transient := urlAllowedFunc(req.URL.String())
	if !allowed {
		if transient {
			return errors.New("重定向目标域名解析失败")
		}
		return errRedirectUnsafe
	}
	return nil
}

// downloadClient 下载专用客户端，不设整体 Timeout（由读空闲超时与取消上下文控制），并在重定向前复检 SSRF
var downloadClient = &http.Client{
	Transport:     downloadTransport,
	CheckRedirect: redirectSSRFCheck,
}

// downloadBuf 下载读缓冲：doDownload 仅由 downloadWorker 串行调用，复用避免每次 256KB 分配
var downloadBuf = make([]byte, 256*1024)

// urlHost 提取 URL 的小写主机名，用于避免连续命中同一域名触发风控
func urlHost(rawURL string) string {
	u, err := url.Parse(rawURL)
	if err != nil {
		return ""
	}
	return strings.ToLower(u.Hostname())
}

// hasUsableURL 检查是否存在至少一个非 failed 的有效下载源（调用方需持有 mu）
func (app *App) hasUsableURL() bool {
	for i := range app.config.URLs {
		u := &app.config.URLs[i]
		if u.URL != "" && u.Status != statusFailed {
			return true
		}
	}
	return false
}

// pickFromShufflePool 使用洗牌轮询并优先避开上一轮域名/URL，减少连击同一 CDN 触发风控
func (app *App) pickFromShufflePool(indices []int) *URLEntry {
	if len(indices) == 0 {
		return nil
	}
	if app.shuffleBagUsed == nil {
		app.shuffleBagUsed = make(map[string]bool)
	}
	var avail []int
	for _, idx := range indices {
		if !app.shuffleBagUsed[app.config.URLs[idx].URL] {
			avail = append(avail, idx)
		}
	}
	if len(avail) == 0 {
		for _, idx := range indices {
			delete(app.shuffleBagUsed, app.config.URLs[idx].URL)
		}
		avail = append(avail, indices...)
	}
	var diffHost, diffURL []int
	for _, idx := range avail {
		u := app.config.URLs[idx].URL
		if app.lastPickedHost != "" && urlHost(u) != app.lastPickedHost {
			diffHost = append(diffHost, idx)
		}
		if app.lastPickedURL != "" && u != app.lastPickedURL {
			diffURL = append(diffURL, idx)
		}
	}
	pool := avail
	if len(diffHost) > 0 {
		pool = diffHost
	} else if len(diffURL) > 0 {
		pool = diffURL
	}
	chosen := &app.config.URLs[pool[rand.Intn(len(pool))]]
	app.lastPickedURL = chosen.URL
	app.lastPickedHost = urlHost(chosen.URL)
	app.shuffleBagUsed[chosen.URL] = true
	return chosen
}

// pickEarliestAvoid 在所有候选均处于避让期时选择最早结束避让的条目
func (app *App) pickEarliestAvoid(indices []int) *URLEntry {
	if len(indices) == 0 {
		return nil
	}
	bestIdx := indices[0]
	for _, idx := range indices[1:] {
		cur := app.config.URLs[idx]
		best := app.config.URLs[bestIdx]
		if cur.AvoidUntil < best.AvoidUntil ||
			(cur.AvoidUntil == best.AvoidUntil && cur.URL != app.lastPickedURL && best.URL == app.lastPickedURL) {
			bestIdx = idx
		}
	}
	chosen := &app.config.URLs[bestIdx]
	app.lastPickedURL = chosen.URL
	app.lastPickedHost = urlHost(chosen.URL)
	if app.shuffleBagUsed == nil {
		app.shuffleBagUsed = make(map[string]bool)
	}
	app.shuffleBagUsed[chosen.URL] = true
	return chosen
}

// pickNextURLExcluding 按优先级与防连击策略选源，跳过 exclude 中的地址（调用方需持有 mu）。
// 优先级：{normal,unknown}就绪 > {normal,unknown}避让中 > slow就绪 > slow避让中；failed 跳过。
// triggeredBySlow=true 表示慢切换触发，绝不兜底 slow。
func (app *App) pickNextURLExcluding(triggeredBySlow bool, exclude map[string]bool) *URLEntry {
	nowUnix := time.Now().Unix()
	var normalReady, normalAvoid, slowReady, slowAvoid []int
	for i := range app.config.URLs {
		u := &app.config.URLs[i]
		if u.URL == "" || (exclude != nil && exclude[u.URL]) {
			continue
		}
		avoided := u.AvoidUntil > nowUnix
		switch u.Status {
		case statusNormal, statusUnknown:
			if avoided {
				normalAvoid = append(normalAvoid, i)
			} else {
				normalReady = append(normalReady, i)
			}
		case statusSlow:
			if avoided {
				slowAvoid = append(slowAvoid, i)
			} else {
				slowReady = append(slowReady, i)
			}
		}
	}
	if len(normalReady) > 0 {
		return app.pickFromShufflePool(normalReady)
	}
	if len(normalAvoid) > 0 {
		return app.pickEarliestAvoid(normalAvoid)
	}
	if triggeredBySlow {
		return nil // 慢切换不兑底 slow
	}
	if len(slowReady) > 0 {
		return app.pickFromShufflePool(slowReady)
	}
	if len(slowAvoid) > 0 {
		return app.pickEarliestAvoid(slowAvoid)
	}
	return nil
}

// hasCandidateExcluding 无副作用探测是否还有除 exclude 外的可用源（调用方需持有 mu）
func (app *App) hasCandidateExcluding(triggeredBySlow bool, exclude map[string]bool) bool {
	for i := range app.config.URLs {
		u := &app.config.URLs[i]
		if u.URL == "" || (exclude != nil && exclude[u.URL]) {
			continue
		}
		if u.Status == statusNormal || u.Status == statusUnknown {
			return true
		}
		if !triggeredBySlow && u.Status == statusSlow {
			return true
		}
	}
	return false
}

// pickNextURL 选源入口：triggeredBySlow=true 表示慢切换触发（候选={normal,unknown}）；
// false 表示新轮次（优先 {normal,unknown}，无则用 slow 兜底，failed 不选）。
func (app *App) pickNextURL(triggeredBySlow bool) *URLEntry {
	return app.pickNextURLExcluding(triggeredBySlow, nil)
}

// findURLEntry 返回指定 URL 的条目指针，找不到返回 nil
func (app *App) findURLEntry(rawURL string) *URLEntry {
	for i := range app.config.URLs {
		if app.config.URLs[i].URL == rawURL { return &app.config.URLs[i] }
	}
	return nil
}

// classifyHTTPStatus 根据 HTTP 状态码与 Retry-After 划分故障类型与简要描述
func classifyHTTPStatus(code int, retryAfter time.Duration) (string, string) {
	switch {
	case code == http.StatusTooManyRequests || (code == http.StatusServiceUnavailable && retryAfter > 0):
		return failKindRateLimit, fmt.Sprintf("HTTP %d 限流", code)
	case code == http.StatusUnauthorized || code == http.StatusForbidden:
		return failKindForbidden, fmt.Sprintf("HTTP %d 拒绝访问", code)
	case code == http.StatusBadRequest || code == http.StatusNotFound || code == http.StatusGone ||
		(code >= 400 && code < 500 && code != http.StatusRequestTimeout && code != http.StatusTooManyRequests):
		return failKindNotFound, fmt.Sprintf("HTTP %d 不可用", code)
	default:
		return failKindTransient, fmt.Sprintf("HTTP %d", code)
	}
}

// shortErrMsg 提取简短可读的错误描述，避免长 URL/堆栈污染界面副文案
func shortErrMsg(err error) string {
	if err == nil {
		return ""
	}
	if errors.Is(err, errReadStall) {
		return "读流超时"
	}
	if errors.Is(err, errRedirectUnsafe) {
		return "重定向目标地址不安全"
	}
	var statusErr *httpStatusError
	if errors.As(err, &statusErr) {
		_, reason := classifyHTTPStatus(statusErr.StatusCode, statusErr.RetryAfter)
		return reason
	}
	if errors.Is(err, io.ErrUnexpectedEOF) {
		return "unexpected EOF"
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return "请求超时"
	}
	s := err.Error()
	switch {
	case strings.Contains(s, "connection reset by peer"):
		return "connection reset by peer"
	case strings.Contains(s, "broken pipe"):
		return "broken pipe"
	case strings.Contains(s, "no such host"):
		return "域名解析失败"
	case strings.Contains(s, "connection refused"):
		return "连接被拒绝"
	case strings.Contains(s, "i/o timeout") || strings.Contains(s, "Client.Timeout"):
		return "网络超时"
	}
	if len(s) > 80 {
		return s[:80] + "..."
	}
	return s
}

// formatDurationShort 格式化时长为紧凑中文表达（如 15分、2小时30分）
func formatDurationShort(d time.Duration) string {
	if d <= 0 {
		return "0秒"
	}
	sec := int(d.Seconds())
	if sec < 60 {
		if sec < 1 {
			sec = 1
		}
		return fmt.Sprintf("%d秒", sec)
	}
	min := sec / 60
	if min < 60 {
		remSec := sec % 60
		if remSec == 0 {
			return fmt.Sprintf("%d分", min)
		}
		return fmt.Sprintf("%d分%d秒", min, remSec)
	}
	h := min / 60
	remMin := min % 60
	if remMin == 0 {
		return fmt.Sprintf("%d小时", h)
	}
	return fmt.Sprintf("%d小时%d分", h, remMin)
}

// recordTransientFailureLocked 累加瞬时失败计数，达到阈值后才标为 failed 并进入指数退避（调用方需持有 mu）
func (app *App) recordTransientFailureLocked(curEntry *URLEntry, reason string) {
	if curEntry == nil {
		return
	}
	curEntry.FailCount++
	curEntry.FailKind = failKindTransient
	curEntry.LastError = reason
	if curEntry.FailCount < transientFailThreshold {
		avoidMin := 5 + rand.Intn(6) // 5~10 分钟软避让
		curEntry.AvoidUntil = time.Now().Add(time.Duration(avoidMin) * time.Minute).Unix()
		app.addLog(fmt.Sprintf("下载临时异常(%d/%d): %s (%s)，暂保留源状态并切换其他源",
			curEntry.FailCount, transientFailThreshold, curEntry.URL, reason))
	} else {
		curEntry.Status = statusFailed
		curEntry.PermanentFail = false
		curEntry.BackoffLevel++
		curEntry.AvoidUntil = 0
		cd := computeBackoff(failKindTransient, curEntry.BackoffLevel-1, 0)
		curEntry.NextRetryAt = time.Now().Add(cd).Unix()
		app.addLog(fmt.Sprintf("连续失败 %d 次已标失败(%s)，冷却 %s 后自动探活（预计 %s）: %s",
			curEntry.FailCount, reason, formatDurationShort(cd),
			time.Unix(curEntry.NextRetryAt, 0).Format("15:04:05"), curEntry.URL))
	}
	app.saveConfig()
}

// recordDownloadFailure 对下载失败做错误分级：
// - 已传输 >=1MB 后的非 HTTP 错误视为中途断流：不标 failed，设短避让期，返回 partialSuccess=true
// - 429/403/404 等显式风控或失效状态码：立即标 failed 并进入对应长冷却
// - 其余建连/5xx/小包超时错误：连续失败满阈值（默认 3 次）再标 failed
func (app *App) recordDownloadFailure(rawURL string, downloaded uint64, err error) (partialSuccess bool) {
	curEntry := app.findURLEntry(rawURL)
	if curEntry == nil {
		return false
	}

	if errors.Is(err, errRedirectUnsafe) {
		curEntry.Status = statusFailed
		curEntry.PermanentFail = true
		curEntry.FailKind = failKindPermanent
		curEntry.LastError = "重定向目标地址不安全"
		curEntry.NextRetryAt = 0
		curEntry.AvoidUntil = 0
		app.addLog("下载重定向目标不安全，已标记永久失败: " + rawURL)
		app.saveConfig()
		return false
	}

	var statusErr *httpStatusError
	if errors.As(err, &statusErr) {
		kind, reason := classifyHTTPStatus(statusErr.StatusCode, statusErr.RetryAfter)
		if kind == failKindTransient {
			app.recordTransientFailureLocked(curEntry, reason)
			return false
		}
		curEntry.Status = statusFailed
		curEntry.PermanentFail = false
		curEntry.FailKind = kind
		curEntry.LastError = reason
		curEntry.FailCount++
		curEntry.BackoffLevel++
		curEntry.AvoidUntil = 0
		cd := computeBackoff(kind, curEntry.BackoffLevel-1, statusErr.RetryAfter)
		curEntry.NextRetryAt = time.Now().Add(cd).Unix()
		app.addLog(fmt.Sprintf("下载异常(%s)，已标失败并冷却 %s（预计 %s 自动探活）: %s",
			reason, formatDurationShort(cd), time.Unix(curEntry.NextRetryAt, 0).Format("15:04:05"), rawURL))
		app.saveConfig()
		return false
	}

	reason := shortErrMsg(err)
	if downloaded >= midStreamMinBytes {
		if curEntry.Status == statusUnknown {
			curEntry.Status = statusNormal
		}
		curEntry.FailCount = 0
		curEntry.BackoffLevel = 0
		curEntry.FailKind = ""
		curEntry.LastError = ""
		curEntry.NextRetryAt = 0
		curEntry.PermanentFail = false
		avoidMin := 15 + rand.Intn(16) // 15~30 分钟防连击避让
		curEntry.AvoidUntil = time.Now().Add(time.Duration(avoidMin) * time.Minute).Unix()
		app.addLog(fmt.Sprintf("下载中途断开(%s，已传输 %s)，保留源状态并避让 %d 分钟: %s",
			reason, formatBytes(downloaded), avoidMin, rawURL))
		app.saveConfig()
		return true
	}

	app.recordTransientFailureLocked(curEntry, reason)
	return false
}

// waitRecoverySleep 在等待恢复态按指定时长休眠，可被停止、可用源出现、调度/限额变化或 recoveryWakeCh 立即唤醒
func (app *App) waitRecoverySleep(d time.Duration) bool {
	if d <= 0 {
		return false
	}
	timer := time.NewTimer(d)
	defer timer.Stop()
	ticker := time.NewTicker(2 * time.Second)
	defer ticker.Stop()
	for {
		if !app.isRunning.Load() {
			return true
		}
		select {
		case <-timer.C:
			return false
		case <-ticker.C:
			if !app.isRunning.Load() {
				return true
			}
			app.mu.Lock()
			wake := app.hasUsableURL() || !app.isInSchedule() || app.isQuotaReached()
			app.mu.Unlock()
			if wake {
				return true
			}
		case <-app.recoveryWakeCh:
			return true
		}
	}
}

// runWaitingRecovery 全源失效保活等待：绝不关闭 Enabled，按 5m→10m→20m→30m 退避错峰探活直到至少一源恢复
func (app *App) runWaitingRecovery() {
	app.mu.Lock()
	if app.hasUsableURL() || len(app.config.URLs) == 0 {
		app.mu.Unlock()
		return
	}
	app.status = "waiting_recovery"
	app.currentURL = ""
	app.shouldStop.Store(false)

	allPermanent := true
	for i := range app.config.URLs {
		u := &app.config.URLs[i]
		if u.URL != "" && !u.PermanentFail {
			allPermanent = false
			break
		}
	}
	if allPermanent {
		app.addLog("所有地址均为非法或内网地址，进入等待恢复状态，请修正配置或手动恢复")
	} else {
		app.addLog("没有可用下载地址，进入等待恢复状态，将按退避策略自动探活")
	}
	app.mu.Unlock()

	allDownStep := 0
	for {
		if !app.isRunning.Load() {
			return
		}
		app.mu.Lock()
		if len(app.config.URLs) == 0 || !app.isInSchedule() || app.isQuotaReached() {
			app.mu.Unlock()
			return
		}
		if app.hasUsableURL() {
			app.status = "running"
			app.addLog("检测到可用下载地址，自动恢复运行")
			app.mu.Unlock()
			return
		}

		nowUnix := time.Now().Unix()
		type candidate struct {
			url         string
			nextRetryAt int64
			failKind    string
		}
		var candidates []candidate
		var earliestAny int64
		allRateLimit := true
		for i := range app.config.URLs {
			u := &app.config.URLs[i]
			if u.URL == "" || u.Status != statusFailed || u.PermanentFail {
				continue
			}
			candidates = append(candidates, candidate{url: u.URL, nextRetryAt: u.NextRetryAt, failKind: u.FailKind})
			if u.FailKind != failKindRateLimit {
				allRateLimit = false
			}
			if earliestAny == 0 || u.NextRetryAt < earliestAny {
				earliestAny = u.NextRetryAt
			}
		}
		app.mu.Unlock()

		stepIdx := allDownStep
		if stepIdx >= len(allDownBackoffs) {
			stepIdx = len(allDownBackoffs) - 1
		}
		waitDur := jitterDuration(allDownBackoffs[stepIdx])
		if len(candidates) == 0 {
			waitDur = 5 * time.Minute
		} else if earliestAny <= nowUnix {
			waitDur = 0
		} else {
			untilEarliest := time.Duration(earliestAny-nowUnix) * time.Second
			if allRateLimit {
				waitDur = untilEarliest
			} else if untilEarliest < waitDur {
				waitDur = untilEarliest
			}
			if waitDur < minRecoveryWait {
				waitDur = minRecoveryWait
			}
		}

		if waitDur > 0 {
			if woke := app.waitRecoverySleep(waitDur); woke {
				continue
			}
		}
		if !app.isRunning.Load() {
			return
		}

		app.mu.Lock()
		if len(app.config.URLs) == 0 || !app.isInSchedule() || app.isQuotaReached() {
			app.mu.Unlock()
			return
		}
		if app.hasUsableURL() {
			app.status = "running"
			app.addLog("检测到可用下载地址，自动恢复运行")
			app.mu.Unlock()
			return
		}
		nowUnix = time.Now().Unix()
		var toProbe []candidate
		var fallback []candidate
		for i := range app.config.URLs {
			u := &app.config.URLs[i]
			if u.URL == "" || u.Status != statusFailed || u.PermanentFail {
				continue
			}
			c := candidate{url: u.URL, nextRetryAt: u.NextRetryAt, failKind: u.FailKind}
			if u.NextRetryAt <= nowUnix {
				toProbe = append(toProbe, c)
			} else if u.FailKind != failKindRateLimit {
				fallback = append(fallback, c)
			}
		}
		if len(toProbe) == 0 && len(fallback) > 0 {
			sort.Slice(fallback, func(i, j int) bool {
				return fallback[i].nextRetryAt < fallback[j].nextRetryAt
			})
			toProbe = append(toProbe, fallback[0])
		} else {
			sort.Slice(toProbe, func(i, j int) bool {
				return toProbe[i].nextRetryAt < toProbe[j].nextRetryAt
			})
		}
		app.mu.Unlock()

		if len(toProbe) == 0 {
			if allDownStep < len(allDownBackoffs)-1 {
				allDownStep++
			}
			continue
		}

		recovered := false
		for idx, c := range toProbe {
			if !app.isRunning.Load() {
				return
			}
			if idx > 0 {
				if woke := app.waitRecoverySleep(2 * time.Second); woke {
					break
				}
			}
			app.mu.Lock()
			if !app.isInSchedule() || app.isQuotaReached() || (app.probingURLs != nil && app.probingURLs[c.url]) {
				app.mu.Unlock()
				continue
			}
			if app.probingURLs == nil {
				app.probingURLs = make(map[string]bool)
			}
			app.probingURLs[c.url] = true
			app.mu.Unlock()

			ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
			outcome := probeURL(ctx, c.url)
			cancel()

			app.mu.Lock()
			delete(app.probingURLs, c.url)
			entry := app.findURLEntry(c.url)
			if entry != nil && entry.Status == statusFailed {
				if outcome.OK {
					app.resetEntryHealth(entry, statusNormal, true)
					app.status = "running"
					app.addLog("等待恢复探活成功，自动恢复下载: " + c.url)
					app.saveConfig()
					app.mu.Unlock()
					recovered = true
					break
				}
				if outcome.Permanent {
					entry.PermanentFail = true
					entry.FailKind = failKindPermanent
					entry.LastError = outcome.ErrMsg
					entry.NextRetryAt = 0
					app.addLog("探活确认永久不可用: " + c.url + " (" + outcome.ErrMsg + ")")
				} else {
					entry.BackoffLevel++
					entry.FailKind = outcome.FailKind
					entry.LastError = outcome.ErrMsg
					cd := computeBackoff(outcome.FailKind, entry.BackoffLevel-1, outcome.RetryAfter)
					candidateRetry := time.Now().Add(cd).Unix()
					if candidateRetry > entry.NextRetryAt {
						entry.NextRetryAt = candidateRetry
					}
					app.addLog(fmt.Sprintf("等待恢复探活仍失败(%s)，预计 %s 再次探活: %s",
						outcome.ErrMsg, time.Unix(entry.NextRetryAt, 0).Format("15:04:05"), c.url))
				}
				app.saveConfig()
			}
			app.mu.Unlock()
		}

		if recovered {
			return
		}
		if allDownStep < len(allDownBackoffs)-1 {
			allDownStep++
		}
	}
}

// downloadWorker 主下载循环：检查调度/额度 → 故障转移轮换选源 → 执行下载 → 休眠或保活恢复
func (app *App) downloadWorker() {
	for {
		if !app.isRunning.Load() {
			t := time.NewTimer(time.Second)
			select {
			case <-t.C:
			case <-app.sleepWakeCh:
				t.Stop()
			}
			continue
		}

		app.mu.Lock()
		if !app.isInSchedule() {
			app.status = "out_of_schedule"; app.shouldStop.Store(true)
			app.currentURL = ""
			app.mu.Unlock(); app.sleepWithCheck(30); continue
		}
		if app.isQuotaReached() {
			app.status = "quota_reached"; app.shouldStop.Store(true)
			app.currentURL = ""
			app.mu.Unlock(); app.sleepWithCheck(60); continue
		}
		if len(app.config.URLs) == 0 {
			app.addLog("没有配置下载地址，服务已停止")
			app.isRunning.Store(false); app.status = "stopped"; app.shouldStop.Store(true)
			app.stats.Enabled = false; app.saveStats()
			app.mu.Unlock(); continue
		}
		if !app.hasUsableURL() {
			app.mu.Unlock()
			app.runWaitingRecovery()
			continue
		}
		sleepMin := app.config.SleepMinMinutes; sleepMax := app.config.SleepMaxMinutes
		sleepDisabled := app.config.SleepDisabled
		app.mu.Unlock()

		var roundSucceeded, stopped bool
		var forcedNextURL string
		triedInRound := make(map[string]bool)

		for {
			if !app.isRunning.Load() {
				stopped = true
				break
			}

			app.mu.Lock()
			if !app.isInSchedule() || app.isQuotaReached() || len(app.config.URLs) == 0 {
				app.mu.Unlock()
				stopped = true
				break
			}
			var u string
			if forcedNextURL != "" {
				u = forcedNextURL
				forcedNextURL = ""
			} else {
				entry := app.pickNextURLExcluding(false, triedInRound)
				if entry == nil {
					app.mu.Unlock()
					break
				}
				u = entry.URL
			}
			app.mu.Unlock()

			allowed, transient := urlAllowedFunc(u)
			if !allowed {
				app.mu.Lock()
				triedInRound[u] = true
				curEntry := app.findURLEntry(u)
				if transient {
					if time.Since(app.lastDNSSkipLog) > time.Minute {
						app.lastDNSSkipLog = time.Now()
						app.addLog("暂时无法解析域名，本轮跳过: " + u)
					}
					if curEntry != nil {
						app.recordTransientFailureLocked(curEntry, "域名解析失败")
					}
				} else {
					app.addLog("URL 不安全或非法，已标记永久失败: " + u)
					if curEntry != nil {
						curEntry.Status = statusFailed
						curEntry.PermanentFail = true
						curEntry.FailKind = failKindPermanent
						curEntry.LastError = "非法或内网地址"
						curEntry.NextRetryAt = 0
						curEntry.AvoidUntil = 0
						app.saveConfig()
					}
				}
				hasMore := app.hasCandidateExcluding(false, triedInRound)
				app.mu.Unlock()
				if hasMore && app.isRunning.Load() {
					app.sleepWithCheck(2)
					continue
				}
				break
			}

			// 进入下载：锁内复检运行状态，防止 DNS 耗时期间已停服或超限额却回写 running
			app.mu.Lock()
			if !app.isRunning.Load() || app.shouldStop.Load() {
				app.mu.Unlock()
				stopped = true
				break
			}
			app.currentURL = u
			app.currentURLStart = time.Now()
			app.shouldSwitch.Store(false)
			app.sessionSlowTriggered = false
			app.noCandidateNotified = false
			app.status = "running"; app.shouldStop.Store(false)
			app.logDownloadStart(u)
			app.mu.Unlock()

			downloaded, err := app.doDownload(u)

			app.mu.Lock()
			app.currentURL = ""
			curEntry := app.findURLEntry(u)
			switch {
			case errors.Is(err, errUserStop):
				if downloaded > 0 {
					app.addProgress(u, downloaded)
					app.flushProgress()
				}
				app.mu.Unlock()
				stopped = true
			case errors.Is(err, errSlowSwitch):
				app.addLog(fmt.Sprintf("低速切换，已传输 %s", formatBytes(downloaded)))
				triedInRound[u] = true
				next := app.pickNextURLExcluding(true, triedInRound)
				if next != nil {
					forcedNextURL = next.URL
					app.mu.Unlock()
					continue // 慢切换不休眠，直接切换至下一候选源
				}
				app.addLog("无可用候选源，当前源继续慢跑")
				roundSucceeded = true
				app.mu.Unlock()
			case err != nil:
				triedInRound[u] = true
				partialSuccess := app.recordDownloadFailure(u, downloaded, err)
				if partialSuccess {
					roundSucceeded = true
					app.mu.Unlock()
				} else {
					hasMore := app.hasCandidateExcluding(false, triedInRound)
					app.mu.Unlock()
					if hasMore && app.isRunning.Load() {
						app.sleepWithCheck(2 + rand.Intn(3))
						continue
					}
				}
			default: // EOF 正常完成，或被停止/调度外/限额打断
				interrupted := !app.isRunning.Load() || app.shouldStop.Load()
				if interrupted {
					if downloaded > 0 {
						app.addProgress(u, downloaded)
						app.flushProgress()
					}
					app.mu.Unlock()
					stopped = true
				} else {
					if app.sessionSlowTriggered {
						app.addLog(fmt.Sprintf("下载完成但低速未恢复: %s", formatBytes(downloaded)))
					} else {
						app.addProgress(u, downloaded)
						app.resetEntryHealth(curEntry, statusNormal, true)
						app.saveConfig()
					}
					roundSucceeded = true
					app.mu.Unlock()
				}
			}
			break
		}

		if !app.isRunning.Load() || stopped { continue }
		app.mu.Lock()
		inSched := app.isInSchedule()
		quotaHit := app.isQuotaReached()
		hasUsable := app.hasUsableURL()
		app.mu.Unlock()
		if !inSched || quotaHit { continue }
		if !hasUsable {
			app.runWaitingRecovery()
			continue
		}

		// 休息逻辑：有有效流量或全部已试失败源均未触发全灭时休眠（sleepDisabled 下全失败保底等 30s 防轰炸）
		if !roundSucceeded && sleepDisabled {
			app.mu.Lock()
			app.status = "sleeping"
			app.addLog("本轮可用地址均异常，等待 30 秒后重试")
			app.mu.Unlock()
			app.sleepWithCheck(30)
			continue
		}
		if !sleepDisabled {
			if sleepMax < sleepMin { sleepMax = sleepMin }
			sleepMinSec := sleepMin * 60; sleepMaxSec := sleepMax * 60
			sleepSec := sleepMinSec
			if sleepMaxSec > sleepMinSec { sleepSec = rand.Intn(sleepMaxSec-sleepMinSec) + sleepMinSec }
			app.mu.Lock(); app.status = "sleeping"
			if sleepSec > 0 {
				if roundSucceeded {
					app.addLog(fmt.Sprintf("休息 %d 分 %d 秒", sleepSec/60, sleepSec%60))
				} else {
					app.addLog(fmt.Sprintf("本轮可用地址均失败，休息 %d 分 %d 秒", sleepSec/60, sleepSec%60))
				}
			}
			app.mu.Unlock()
			app.sleepWithCheck(sleepSec)
		}
	}
}

// classifyCancel 将 context.Cause 归类为语义化的下载中断错误
func classifyCancel(cause error, stallTimeout time.Duration) error {
	switch {
	case errors.Is(cause, errUserStop):
		return errUserStop
	case errors.Is(cause, errSlowSwitch):
		return errSlowSwitch
	case errors.Is(cause, errReadStall):
		return fmt.Errorf("%w（%s 无数据）", errReadStall, formatDurationShort(stallTimeout))
	default:
		return cause
	}
}

// sleepContext 可被 ctx 立即中断的休眠，睡满返回 true，被取消返回 false
func sleepContext(ctx context.Context, d time.Duration) bool {
	if d <= 0 { return true }
	t := time.NewTimer(d)
	defer t.Stop()
	select {
	case <-t.C:
		return true
	case <-ctx.Done():
		return false
	}
}

// doDownload 执行单次 HTTP 下载，按速率限制节流并累计流量。
// 通过带 cause 的 context 统一响应用户停止/调度限额、慢速切源与读空闲超时，
// 避免黑洞 TCP 连接永久阻塞在 resp.Body.Read。
func (app *App) doDownload(rawURL string) (uint64, error) {
	ctx, cancel := context.WithCancelCause(context.Background())

	app.mu.Lock()
	if app.shouldStop.Load() || !app.isRunning.Load() {
		app.mu.Unlock()
		cancel(nil)
		return 0, errUserStop
	}
	if app.shouldSwitch.Load() {
		app.mu.Unlock()
		cancel(nil)
		return 0, errSlowSwitch
	}
	app.downloadCancel = cancel
	stallTimeout := app.stallTimeout()
	app.mu.Unlock()

	// defer LIFO：先执行后注册的 resp.Body.Close()（保证正常 EOF 连接复用），最后注销并 cancel
	defer func() {
		app.mu.Lock()
		app.downloadCancel = nil
		app.mu.Unlock()
		cancel(nil)
	}()

	req, err := http.NewRequestWithContext(ctx, "GET", rawURL, nil)
	if err != nil { return 0, err }
	req.Header.Set("User-Agent", userAgents[rand.Intn(len(userAgents))])
	req.Header.Set("Accept", "*/*")
	req.Header.Set("Accept-Language", "zh-CN,zh;q=0.9,en;q=0.8")

	resp, err := downloadClient.Do(req)
	if err != nil {
		if cause := context.Cause(ctx); cause != nil {
			return 0, classifyCancel(cause, stallTimeout)
		}
		return 0, err
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return 0, &httpStatusError{
			StatusCode: resp.StatusCode,
			RetryAfter: parseRetryAfter(resp.Header.Get("Retry-After")),
		}
	}

	// 读空闲看门狗：仅在等待 Read 返回期间计时，收到数据即停表（限速休眠不计入超时）；
	// 初始给长时长后立即 Stop，由循环按 stallTimeout 重置，消除极短超时下初始化竞态。
	stallTimer := time.AfterFunc(time.Hour, func() {
		cancel(errReadStall)
	})
	stallTimer.Stop()
	defer stallTimer.Stop()

	buf := downloadBuf
	var total uint64; var chunkBytes int64; chunkStart := time.Now()
	limitMbps := app.currentSpeedLimit.Load()
	if limitMbps <= 0 { limitMbps = 1 }
	bytesPerSec := limitMbps * 1_000_000 / 8
	chunkTarget := bytesPerSec / 4
	if chunkTarget < 64*1024 { chunkTarget = 64 * 1024 }

	armed := false
	for {
		if cause := context.Cause(ctx); cause != nil {
			stallTimer.Stop()
			return total, classifyCancel(cause, stallTimeout)
		}
		if !armed {
			stallTimer.Reset(stallTimeout)
			armed = true
		}
		n, readErr := resp.Body.Read(buf)
		if n > 0 {
			stallTimer.Stop()
			armed = false
			total += uint64(n); chunkBytes += int64(n)
			app.bytesAccumulator.Add(uint64(n)); app.bytesThisSecond.Add(uint64(n))
			if chunkBytes >= chunkTarget {
				elapsed := time.Since(chunkStart)
				expected := time.Duration(float64(chunkBytes) / float64(bytesPerSec) * float64(time.Second))
				if expected > elapsed {
					if !sleepContext(ctx, expected-elapsed) {
						return total, classifyCancel(context.Cause(ctx), stallTimeout)
					}
				}
				// 在当前块节流完成后再读取最新限速，避免动态骤降限速时单次 sleep 过长
				limitMbps = app.currentSpeedLimit.Load()
				if limitMbps <= 0 { limitMbps = 1 }
				bytesPerSec = limitMbps * 1_000_000 / 8
				chunkTarget = bytesPerSec / 4
				if chunkTarget < 64*1024 { chunkTarget = 64 * 1024 }
				chunkBytes = 0; chunkStart = time.Now()
			}
		}
		if readErr != nil {
			stallTimer.Stop()
			if readErr == io.EOF { return total, nil }
			if cause := context.Cause(ctx); cause != nil {
				return total, classifyCancel(cause, stallTimeout)
			}
			return total, readErr
		}
	}
}

// --- 后台协程 ---

// speedTracker 每秒更新速率、累计流量、检查调度/额度状态
func (app *App) speedTracker() {
	for range time.NewTicker(time.Second).C {
		delta := app.bytesAccumulator.Swap(0)
		speedBytes := app.bytesThisSecond.Swap(0)
		app.mu.Lock()
		if delta > 0 { app.stats.TodayBytes += delta }
		app.checkDateChange()
		mbps := float64(speedBytes) * 8 / 1e6
		if !app.isRunning.Load() || app.status != "running" {
			// 非下载态（休眠/停止/调度外/限额外）记 -1 哨兵：慢判定跳过，
			// 避免空闲秒被误计为低速导致误切换
			mbps = -1
		}
		app.speedMbps = mbps
		if app.speedMbps < 0 { app.speedMbps = 0 } // 实时速率对前端展示为 0
		app.speedHistory = append(app.speedHistory, mbps)
		if len(app.speedHistory) > 60 { app.speedHistory = app.speedHistory[len(app.speedHistory)-60:] }
		if app.isRunning.Load() {
			was := app.status
			if !app.isInSchedule() {
				app.shouldStop.Store(true); app.status = "out_of_schedule"
				app.cancelDownloadLocked(errUserStop)
				if was != "out_of_schedule" {
					app.signalRecoveryWake()
					app.signalSleepWake()
				}
			} else if app.isQuotaReached() {
				app.shouldStop.Store(true); app.status = "quota_reached"
				app.cancelDownloadLocked(errUserStop)
				if was != "quota_reached" {
					app.signalRecoveryWake()
					app.signalSleepWake()
				}
			} else {
				app.shouldStop.Store(false)
				if was == "out_of_schedule" || was == "quota_reached" {
					app.signalSleepWake()
				}
			}
		}
		app.mu.Unlock()
	}
}

// autoSaver 每 60 秒定时持久化统计并刷日志缓冲（saveStats 对无变化内容自动跳过）
func (app *App) autoSaver() {
	for range time.NewTicker(60 * time.Second).C {
		app.mu.Lock()
		app.saveStats()
		app.flushLogs()
		app.mu.Unlock()
	}
}

// lowSpeedRatio 统计有效采样中低于 minSpeed 的秒数占比（-1 为空闲哨兵，跳过），
// 返回百分整数；无有效采样返回 0（不触发切换）。
func lowSpeedRatio(hist []float64, minSpeed int) int {
	var low, valid int
	for _, v := range hist {
		if v < 0 { continue }
		valid++
		if v < float64(minSpeed) { low++ }
	}
	if valid == 0 { return 0 }
	return low * 100 / valid
}

// slowSwitchJudge 每 5 秒检测当前下载源是否持续低速，必要时触发切换。
// 判定逻辑：speedHistory 最近 60 个采样中，低于 MinSpeedMbps 的秒数占比超阈值 → 慢。
// 每个源开始下载后延迟 60s 才参与判定（兼任预热，避免慢启动误判）。
func (app *App) slowSwitchJudge() {
	for range time.NewTicker(5 * time.Second).C {
		app.mu.Lock()
		// 关闭 / 空闲 / 预热未过 → 跳过
		if app.config.MinSpeedMbps <= 0 || !app.isRunning.Load() || app.status != "running" || app.shouldSwitch.Load() || app.currentURL == "" || app.currentURLStart.IsZero() {
			app.mu.Unlock(); continue
		}
		if time.Since(app.currentURLStart) < 60*time.Second { app.mu.Unlock(); continue }
		cur := app.currentURL
		minSpeed := app.config.MinSpeedMbps
		threshold := app.config.SlowSwitchThreshold
		maxAttempts := app.config.SlowSwitchMaxAttempts
		hist := make([]float64, len(app.speedHistory))
		copy(hist, app.speedHistory)
		app.mu.Unlock()

		// 统计低速秒数占比（跳过空闲哨兵，见 lowSpeedRatio）
		ratio := lowSpeedRatio(hist, minSpeed)
		if ratio <= threshold { continue } // 不慢

		app.mu.Lock()
		// 重获锁后复检：避免下载已停止/已换源/正在切换时重复计数
		if !app.isRunning.Load() || app.status != "running" || app.currentURL != cur || app.shouldSwitch.Load() {
			app.mu.Unlock(); continue
		}
		// 标记本次下载期间触发过慢判定
		app.sessionSlowTriggered = true
		curEntry := app.findURLEntry(cur)
		if curEntry == nil { app.mu.Unlock(); continue }

		// 达最大尝试次数：静默不切（达 max 不重复打日志）
		if curEntry.Attempts >= maxAttempts { app.mu.Unlock(); continue }

		// 检查慢切换候选池（排除当前源后的 {normal,unknown}）
		hasCandidate := false
		for i := range app.config.URLs {
			u := &app.config.URLs[i]
			if u.URL == cur { continue }
			if u.Status == statusNormal || u.Status == statusUnknown { hasCandidate = true; break }
		}

		if hasCandidate {
			curEntry.Status = statusSlow
			curEntry.Attempts++
			app.shouldSwitch.Store(true)
			app.cancelDownloadLocked(errSlowSwitch)
			app.addLog(fmt.Sprintf("%s 速率过低（低速占比 %d%%），切换下一个源（第 %d/%d 次）",
				cur, ratio, curEntry.Attempts, maxAttempts))
			app.saveConfig()
			app.mu.Unlock()
		} else {
			// 无候选：当前源标 slow（若还不是），不切，慢跑，日志去重
			if curEntry.Status != statusSlow { curEntry.Status = statusSlow }
			if !app.noCandidateNotified {
				app.noCandidateNotified = true
				app.addLog(fmt.Sprintf("%s 速率过低但无可用候选源，当前源继续慢跑（请检查链接质量或网络环境）", cur))
				app.saveConfig()
			}
			app.mu.Unlock()
		}
	}
}

// --- HTTP API ---

// handleStatus 返回运行状态、速率、历史流量等实时信息
func (app *App) handleStatus(w http.ResponseWriter, r *http.Request) {
	app.mu.Lock(); defer app.mu.Unlock()
	var uptime int64
	if app.isRunning.Load() { uptime = int64(time.Since(app.startedAt).Seconds()) }
	hist := make([]float64, len(app.speedHistory))
	for i, v := range app.speedHistory {
		if v < 0 { v = 0 } // 空闲哨兵对前端图表按 0 展示
		hist[i] = v
	}
	w.Header().Set("Content-Type", "application/json")
	json.NewEncoder(w).Encode(map[string]interface{}{
		"status": app.status, "stalled": app.isStalledLocked(),
		"speed_mbps": app.speedMbps, "speed_history": hist,
		"today_bytes": app.stats.TodayBytes, "today_date": app.stats.TodayDate,
		"today_quota_gb": app.stats.TodayQuotaGB, "uptime_seconds": uptime,
	})
}

// handleToggle 切换服务启停状态
func (app *App) handleToggle(w http.ResponseWriter, r *http.Request) {
	if r.Method != "POST" { http.Error(w, "", 405); return }
	app.mu.Lock(); defer app.mu.Unlock()
	nowRunning := !app.isRunning.Load(); app.isRunning.Store(nowRunning)
	if nowRunning {
		app.status = "running"; app.shouldStop.Store(false); app.startedAt = time.Now(); app.addLog("服务已启动")
	} else {
		app.status = "stopped"; app.shouldStop.Store(true); app.speedMbps = 0
		app.currentURL = ""; app.shouldSwitch.Store(false)
		app.cancelDownloadLocked(errUserStop)
		downloadTransport.CloseIdleConnections() // 立即释放空闲连接占用的 TLS 内存与 goroutine
		app.addLog("服务已停止")
	}
	app.stats.Enabled = nowRunning
	app.saveStats(); app.flushLogs()
	app.signalRecoveryWake()
	app.signalSleepWake()
	w.Header().Set("Content-Type", "application/json")
	json.NewEncoder(w).Encode(map[string]bool{"is_running": nowRunning})
}

// recoveryProber 后台错峰探活协程：定期扫描已到期的非永久失败源并逐个探活恢复
func (app *App) recoveryProber() {
	ticker := time.NewTicker(recoveryTickInterval)
	defer ticker.Stop()
	for range ticker.C {
		app.runRecoveryProbeOnce()
	}
}

// runRecoveryProbeOnce 执行单轮错峰探活（每次至多探测 1 个最早到期的失败源）
func (app *App) runRecoveryProbeOnce() {
	app.mu.Lock()
	if !app.isRunning.Load() || app.status == "waiting_recovery" || !app.isInSchedule() || app.isQuotaReached() {
		app.mu.Unlock()
		return
	}
	nowUnix := time.Now().Unix()
	var targetURL string
	var earliestRetry int64
	for i := range app.config.URLs {
		u := &app.config.URLs[i]
		if u.URL == "" || u.Status != statusFailed || u.PermanentFail {
			continue
		}
		if u.NextRetryAt > nowUnix {
			continue
		}
		if app.probingURLs != nil && app.probingURLs[u.URL] {
			continue
		}
		if targetURL == "" || u.NextRetryAt < earliestRetry {
			targetURL = u.URL
			earliestRetry = u.NextRetryAt
		}
	}
	if targetURL == "" {
		app.mu.Unlock()
		return
	}
	if app.probingURLs == nil {
		app.probingURLs = make(map[string]bool)
	}
	app.probingURLs[targetURL] = true
	app.mu.Unlock()

	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	outcome := probeURL(ctx, targetURL)
	cancel()

	app.mu.Lock()
	delete(app.probingURLs, targetURL)
	e := app.findURLEntry(targetURL)
	if e != nil && e.Status == statusFailed {
		if outcome.OK {
			app.resetEntryHealth(e, statusNormal, true)
			app.addLog("自动探活恢复正常: " + targetURL)
			app.saveConfig()
			app.signalRecoveryWake()
		} else if outcome.Permanent {
			e.PermanentFail = true
			e.FailKind = failKindPermanent
			e.LastError = outcome.ErrMsg
			e.NextRetryAt = 0
			app.addLog("自动探活确认永久失败: " + targetURL + " (" + outcome.ErrMsg + ")")
			app.saveConfig()
		} else {
			e.BackoffLevel++
			e.FailKind = outcome.FailKind
			e.LastError = outcome.ErrMsg
			cd := computeBackoff(outcome.FailKind, e.BackoffLevel-1, outcome.RetryAfter)
			e.NextRetryAt = time.Now().Add(cd).Unix()
			app.addLog(fmt.Sprintf("自动探活仍失败(%s)，%s 后再次探活: %s",
				outcome.ErrMsg, formatDurationShort(cd), targetURL))
			app.saveConfig()
		}
	}
	app.mu.Unlock()
}

// handleHistory 返回指定月份每日流量数据
func (app *App) handleHistory(w http.ResponseWriter, r *http.Request) {
	month, err := strconv.Atoi(r.URL.Query().Get("month"))
	if err != nil || month < 1 || month > 12 { month = int(time.Now().Month()) }
	app.mu.Lock(); defer app.mu.Unlock()
	year := time.Now().Year()
	lastDay := time.Date(year, time.Month(month)+1, 0, 0, 0, 0, 0, time.Local).Day()
	var totalBytes uint64
	days := make([]map[string]interface{}, 0, lastDay)
	for d := 1; d <= lastDay; d++ {
		dateStr := fmt.Sprintf("%04d-%02d-%02d", year, month, d)
		var b uint64
		if dateStr == app.stats.TodayDate { b = app.stats.TodayBytes } else { b = app.stats.Daily[dateStr] }
		totalBytes += b; days = append(days, map[string]interface{}{"day": d, "bytes": b})
	}
	w.Header().Set("Content-Type", "application/json")
	json.NewEncoder(w).Encode(map[string]interface{}{"month": month, "month_total_bytes": totalBytes, "days": days})
}

// handleLogDates 返回所有可用日志日期列表
func (app *App) handleLogDates(w http.ResponseWriter, r *http.Request) {
	app.mu.Lock(); defer app.mu.Unlock()
	w.Header().Set("Content-Type", "application/json")
	json.NewEncoder(w).Encode(app.getLogDates())
}

// handleLogs 返回指定日期的日志条目，默认返回当日
func (app *App) handleLogs(w http.ResponseWriter, r *http.Request) {
	date := r.URL.Query().Get("date")
	if date != "" && !dateRegexp.MatchString(date) {
		http.Error(w, "Invalid date format", http.StatusBadRequest)
		return
	}
	app.mu.Lock(); defer app.mu.Unlock()
	var entries []LogEntry
	if date == "" || date == app.todayLogsDate { entries = app.todayLogs } else { entries = loadLogsFromFile(date) }
	if entries == nil { entries = []LogEntry{} }
	w.Header().Set("Content-Type", "application/json")
	json.NewEncoder(w).Encode(map[string]interface{}{"entries": entries})
}

// probeTransport 源探测专用传输层：独立于 DefaultTransport 且禁用长连接复用，
// 避免探测忽略 Range 的大文件链接提前关闭响应体时残留未关闭连接。
var probeTransport = &http.Transport{
	DialContext:           (&net.Dialer{Timeout: 8 * time.Second, KeepAlive: 15 * time.Second}).DialContext,
	TLSHandshakeTimeout:   8 * time.Second,
	ResponseHeaderTimeout: 8 * time.Second,
	DisableKeepAlives:     true,
}

// testClient 源探测专用客户端，重定向前同样复检 SSRF
var testClient = &http.Client{
	Transport:     probeTransport,
	Timeout:       10 * time.Second,
	CheckRedirect: redirectSSRFCheck,
}

type probeOutcome struct {
	OK         bool
	StatusCode int
	RetryAfter time.Duration
	FailKind   string
	ErrMsg     string
	Transient  bool
	Permanent  bool
}

// probeURL 使用 GET + Range(0-0) 探测下载源可达性，仅读取至多 1KB 后立即关闭连接，避免不支持 Range 的服务器耗尽超时
func probeURL(ctx context.Context, rawURL string) probeOutcome {
	if rawURL == "" {
		return probeOutcome{OK: false, Permanent: true, FailKind: failKindPermanent, ErrMsg: "地址为空"}
	}
	allowed, transient := urlAllowedFunc(rawURL)
	if !allowed {
		if transient {
			return probeOutcome{OK: false, Transient: true, FailKind: failKindTransient, ErrMsg: "域名解析失败"}
		}
		return probeOutcome{OK: false, Permanent: true, FailKind: failKindPermanent, ErrMsg: "非法或内网地址"}
	}
	req, err := http.NewRequestWithContext(ctx, "GET", rawURL, nil)
	if err != nil {
		return probeOutcome{OK: false, Permanent: true, FailKind: failKindPermanent, ErrMsg: "URL 格式无效"}
	}
	req.Header.Set("Range", "bytes=0-0")
	req.Header.Set("User-Agent", userAgents[rand.Intn(len(userAgents))])
	req.Header.Set("Accept", "*/*")
	req.Header.Set("Accept-Language", "zh-CN,zh;q=0.9,en;q=0.8")
	resp, err := testClient.Do(req)
	if err != nil {
		if errors.Is(err, errRedirectUnsafe) {
			return probeOutcome{OK: false, Permanent: true, FailKind: failKindPermanent, ErrMsg: "重定向目标地址不安全"}
		}
		return probeOutcome{OK: false, FailKind: failKindTransient, ErrMsg: shortErrMsg(err)}
	}
	io.CopyN(io.Discard, resp.Body, 1024)
	resp.Body.Close()
	if resp.StatusCode >= 200 && resp.StatusCode < 400 {
		return probeOutcome{OK: true, StatusCode: resp.StatusCode}
	}
	ra := parseRetryAfter(resp.Header.Get("Retry-After"))
	kind, reason := classifyHTTPStatus(resp.StatusCode, ra)
	return probeOutcome{OK: false, StatusCode: resp.StatusCode, RetryAfter: ra, FailKind: kind, ErrMsg: reason}
}

// handleTestURL 探测指定 URL 的可达性，返回 ok、错误原因和最新条目状态
func (app *App) handleTestURL(w http.ResponseWriter, r *http.Request) {
	rawURL := r.URL.Query().Get("url")
	respondTest := func(ok bool, errMsg string, entry *URLEntry) {
		w.Header().Set("Content-Type", "application/json")
		resp := map[string]interface{}{"ok": ok}
		if errMsg != "" {
			resp["error"] = errMsg
		}
		if entry != nil {
			resp["entry"] = entry
		}
		json.NewEncoder(w).Encode(resp)
	}
	if rawURL == "" {
		respondTest(false, "地址为空", nil)
		return
	}
	ctx, cancel := context.WithTimeout(r.Context(), 10*time.Second)
	defer cancel()
	outcome := probeURL(ctx, rawURL)
	if outcome.Transient {
		// DNS 瞬时失败不改持久化状态，避免一次网络抖动把源洗成 failed
		app.mu.Lock()
		var entryCopy *URLEntry
		if e := app.findURLEntry(rawURL); e != nil {
			c := *e
			entryCopy = &c
		}
		app.mu.Unlock()
		respondTest(false, outcome.ErrMsg, entryCopy)
		return
	}
	entryCopy, wasFailed := app.applyTestResultDetail(rawURL, outcome)
	if outcome.OK && wasFailed {
		app.mu.Lock()
		app.addLog("手动测试通过，已恢复正常: " + rawURL)
		app.mu.Unlock()
	}
	respondTest(outcome.OK, outcome.ErrMsg, entryCopy)
}

// applyTestResult 根据布尔测试结果更新单个 URL 的持久化状态（保留向后兼容签名）
func (app *App) applyTestResult(rawURL string, ok bool) {
	outcome := probeOutcome{OK: ok}
	if !ok {
		outcome.FailKind = failKindTransient
		outcome.ErrMsg = "测试未通过"
	}
	app.applyTestResultDetail(rawURL, outcome)
}

// applyTestResultDetail 根据详细探测结果更新 URL 状态及故障/冷却元数据
func (app *App) applyTestResultDetail(rawURL string, outcome probeOutcome) (entryCopy *URLEntry, wasFailed bool) {
	app.mu.Lock()
	defer app.mu.Unlock()
	e := app.findURLEntry(rawURL)
	if e == nil { return nil, false }
	if outcome.OK {
		if e.Status == statusFailed || e.Status == statusUnknown || e.Status == statusNormal {
			wasFailed = e.Status == statusFailed
			app.resetEntryHealth(e, statusNormal, e.Status != statusNormal)
			if wasFailed {
				app.signalRecoveryWake()
			}
		}
		// slow 不被批量测试洗白
	} else {
		if e.Status == statusNormal || e.Status == statusUnknown || e.Status == statusFailed {
			e.Status = statusFailed
			e.AvoidUntil = 0
			e.LastError = outcome.ErrMsg
			if outcome.Permanent {
				e.PermanentFail = true
				e.FailKind = failKindPermanent
				e.NextRetryAt = 0
			} else {
				e.PermanentFail = false
				kind := outcome.FailKind
				if kind == "" {
					kind = failKindTransient
				}
				e.FailKind = kind
				if e.BackoffLevel < 0 {
					e.BackoffLevel = 0
				}
				cd := computeBackoff(kind, e.BackoffLevel, outcome.RetryAfter)
				e.BackoffLevel++
				e.NextRetryAt = time.Now().Add(cd).Unix()
			}
		}
		// slow/其他不受影响
	}
	app.saveConfig()
	c := *e
	return &c, wasFailed
}

// handleRestoreURL 手动将指定 URL 恢复为正常（清除所有失败、退避与避让状态）
func (app *App) handleRestoreURL(w http.ResponseWriter, r *http.Request) {
	if r.Method != "POST" { http.Error(w, "", 405); return }
	rawURL := r.URL.Query().Get("url")
	app.mu.Lock(); defer app.mu.Unlock()
	e := app.findURLEntry(rawURL)
	if e == nil {
		w.Header().Set("Content-Type", "application/json")
		json.NewEncoder(w).Encode(map[string]bool{"ok": false}); return
	}
	app.resetEntryHealth(e, statusNormal, true)
	app.saveConfig()
	app.signalRecoveryWake()
	app.addLog("手动恢复正常: " + rawURL)
	w.Header().Set("Content-Type", "application/json")
	json.NewEncoder(w).Encode(map[string]bool{"ok": true})
}

// handleRestoreAllURLs 一键恢复所有非正常或带冷却/异常信息的地址为正常状态
func (app *App) handleRestoreAllURLs(w http.ResponseWriter, r *http.Request) {
	if r.Method != "POST" { http.Error(w, "", 405); return }
	app.mu.Lock(); defer app.mu.Unlock()
	restored := 0
	for i := range app.config.URLs {
		u := &app.config.URLs[i]
		if u.URL == "" { continue }
		if u.Status != statusNormal || u.Attempts > 0 || u.FailCount > 0 ||
			u.BackoffLevel > 0 || u.FailKind != "" || u.LastError != "" ||
			u.NextRetryAt > 0 || u.AvoidUntil > 0 || u.PermanentFail {
			app.resetEntryHealth(u, statusNormal, true)
			restored++
		}
	}
	app.saveConfig()
	if restored > 0 {
		app.signalRecoveryWake()
		app.addLog(fmt.Sprintf("已一键恢复 %d 个地址为正常状态", restored))
	}
	w.Header().Set("Content-Type", "application/json")
	json.NewEncoder(w).Encode(map[string]interface{}{"ok": true, "restored": restored})
}

// handleConfig GET 返回当前配置，POST 更新配置
func (app *App) handleConfig(w http.ResponseWriter, r *http.Request) {
	if r.Method == "POST" {
		var cfg Config
		if json.NewDecoder(r.Body).Decode(&cfg) != nil {
			w.Header().Set("Content-Type", "application/json")
			w.WriteHeader(400)
			json.NewEncoder(w).Encode(map[string]interface{}{"ok": false, "error": "请求格式错误"})
			return
		}
		if err := validateConfig(cfg); err != nil {
			w.Header().Set("Content-Type", "application/json")
			w.WriteHeader(400)
			json.NewEncoder(w).Encode(map[string]interface{}{"ok": false, "error": err.Error()})
			return
		}
		app.mu.Lock()
		// URL 的状态与故障/冷却元数据为服务端权威：保留当前服务端状态，仅新增 URL 标 unknown。
		// 避免前端陈旧快照覆盖运行时慢速/失败检测。
		oldEntries := make(map[string]URLEntry, len(app.config.URLs))
		for _, e := range app.config.URLs { oldEntries[e.URL] = e }
		hasNewURL := false
		for i := range cfg.URLs {
			if old, ok := oldEntries[cfg.URLs[i].URL]; ok {
				cfg.URLs[i].Status = old.Status
				cfg.URLs[i].Attempts = old.Attempts
				cfg.URLs[i].FailCount = old.FailCount
				cfg.URLs[i].BackoffLevel = old.BackoffLevel
				cfg.URLs[i].FailKind = old.FailKind
				cfg.URLs[i].LastError = old.LastError
				cfg.URLs[i].NextRetryAt = old.NextRetryAt
				cfg.URLs[i].AvoidUntil = old.AvoidUntil
				cfg.URLs[i].PermanentFail = old.PermanentFail
			} else {
				cfg.URLs[i].Status = statusUnknown
				cfg.URLs[i].Attempts = 0
				cfg.URLs[i].FailCount = 0
				cfg.URLs[i].BackoffLevel = 0
				cfg.URLs[i].FailKind = ""
				cfg.URLs[i].LastError = ""
				cfg.URLs[i].NextRetryAt = 0
				cfg.URLs[i].AvoidUntil = 0
				cfg.URLs[i].PermanentFail = false
				if cfg.URLs[i].URL != "" {
					hasNewURL = true
				}
			}
		}
		app.config = cfg; app.fixConfig(); app.saveConfig()
		if hasNewURL {
			app.signalRecoveryWake()
		}
		app.signalSleepWake()
		sleepInfo := fmt.Sprintf("休息 %d~%d 分钟", app.config.SleepMinMinutes, app.config.SleepMaxMinutes)
		if app.config.SleepDisabled { sleepInfo = "休息已禁用" }
		slowInfo := "慢速切换关闭"
		if app.config.MinSpeedMbps > 0 {
			slowInfo = fmt.Sprintf("慢速切换 %dMbps/占比 %d%%/最大 %d 次",
				app.config.MinSpeedMbps, app.config.SlowSwitchThreshold, app.config.SlowSwitchMaxAttempts)
		}
		app.addLog(fmt.Sprintf("配置已更新: %d Mbps, %s, %d~%d GB/天, %s-%s, %s, 允许公网: %v",
			app.config.SpeedLimitMbps, slowInfo, app.config.DailyQuotaMinGB, app.config.DailyQuotaMaxGB,
			app.config.ScheduleStart, app.config.ScheduleEnd,
			sleepInfo, app.config.AllowPublicAccess))
		if app.stats.TodayQuotaGB < app.config.DailyQuotaMinGB || app.stats.TodayQuotaGB > app.config.DailyQuotaMaxGB {
			app.rollTodayQuota()
		}
		app.mu.Unlock()
		w.Header().Set("Content-Type", "application/json")
		json.NewEncoder(w).Encode(map[string]bool{"ok": true})
		return
	}
	app.mu.Lock(); defer app.mu.Unlock()
	w.Header().Set("Content-Type", "application/json")
	json.NewEncoder(w).Encode(app.config)
}

// --- 安全工具 ---

// isPrivateIP 判断 IP 是否为私有/保留地址（RFC 1918、环回、链路本地、未指定地址等）
func isPrivateIP(ip net.IP) bool {
	if ip.IsUnspecified() || ip.IsLoopback() || ip.IsLinkLocalUnicast() || ip.IsLinkLocalMulticast() {
		return true
	}
	for _, cidr := range privateCIDRs {
		if cidr.Contains(ip) {
			return true
		}
	}
	return false
}

// getRemoteIP 从请求中提取客户端 IP
func getRemoteIP(r *http.Request) string {
	host, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		return r.RemoteAddr
	}
	return host
}

// blockPublicMiddleware 公网访问拦截中间件，未开启公网访问时仅允许私有地址；
// 同时拒绝浏览器跨站请求（Sec-Fetch-Site: cross-site），防止恶意网页借局域网内
// 受害者浏览器 CSRF 修改配置/开启公网访问。非浏览器客户端不带该头，不受影响。
func (app *App) blockPublicMiddleware(next http.HandlerFunc) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		if r.Header.Get("Sec-Fetch-Site") == "cross-site" {
			http.Error(w, "Forbidden", http.StatusForbidden)
			return
		}
		app.mu.Lock()
		allow := app.config.AllowPublicAccess
		app.mu.Unlock()
		if !allow {
			ip := net.ParseIP(getRemoteIP(r))
			if ip == nil || !isPrivateIP(ip) {
				http.Error(w, "Forbidden", http.StatusForbidden)
				return
			}
		}
		next(w, r)
	}
}

// isAllowedURL 校验下载地址安全性：仅允许公网 HTTP(S)，防止 SSRF 攻击。
// transient=true 表示仅因 DNS 暂时失败无法判定，调用方不应据此持久化 failed 状态。
func isAllowedURL(rawURL string) (ok, transient bool) {
	u, err := url.Parse(rawURL)
	if err != nil {
		return false, false
	}
	if u.Scheme != "http" && u.Scheme != "https" {
		return false, false
	}
	hostname := u.Hostname()
	if hostname == "" {
		return false, false
	}
	if hostname == "localhost" || hostname == "[::1]" {
		return false, false
	}
	ip := net.ParseIP(hostname)
	if ip != nil {
		return !isPrivateIP(ip), false
	}
	// DNS 解析后检查所有 IP，防止 DNS Rebinding 绕过（带 10s 超时，避免解析器异常导致阻塞）
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	ips, err := net.DefaultResolver.LookupIP(ctx, "ip", hostname)
	if err != nil { return false, true }
	for _, ip := range ips {
		if isPrivateIP(ip) { return false, false }
	}
	return true, false
}

// --- 工具函数 ---

// formatBytes 字节量格式化为人类可读单位（B/MB/GB/TB）
func formatBytes(b uint64) string {
	switch {
	case b >= 1_000_000_000_000: return fmt.Sprintf("%.2f TB", float64(b)/1e12)
	case b >= 1_000_000_000:     return fmt.Sprintf("%.2f GB", float64(b)/1e9)
	case b >= 1_000_000:         return fmt.Sprintf("%.2f MB", float64(b)/1e6)
	default:                     return fmt.Sprintf("%d B", b)
	}
}

// --- 启动入口 ---

// main 初始化应用、恢复状态、注册路由、启动 HTTP 服务
func main() {
	setLowPriority()

	os.MkdirAll(dataDir, 0755)
	os.MkdirAll(logsDir, 0755)

	app := &App{
		status:         "stopped",
		speedHistory:   make([]float64, 0, 60),
		todayLogsDate:  time.Now().Format("2006-01-02"),
		shuffleBagUsed: make(map[string]bool),
		probingURLs:    make(map[string]bool),
		recoveryWakeCh: make(chan struct{}, 1),
		sleepWakeCh:    make(chan struct{}, 1),
	}

	app.loadConfig()
	app.loadStats()

	// 旧版整文件日志先迁移为 JSONL 追加格式，再加载当日条目
	app.migrateLegacyTodayLog()
	if entries := loadLogsFromFile(app.todayLogsDate); entries != nil {
		app.todayLogs = entries
	}

	if app.stats.TodayQuotaGB <= 0 {
		app.rollTodayQuota()
	}

	// 恢复上次运行状态
	if app.stats.Enabled {
		app.isRunning.Store(true)
		app.shouldStop.Store(false)
		app.status = "running"
		app.startedAt = time.Now()
		app.addLog("程序启动，自动恢复上次运行状态")
	} else {
		app.addLog("DownOnly 初始化完成")
	}

	go app.downloadWorker()
	go app.speedTracker()
	go app.autoSaver()
	go app.slowSwitchJudge()
	go app.recoveryProber()

	http.HandleFunc("/", app.blockPublicMiddleware(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/" { http.NotFound(w, r); return }
		w.Header().Set("Content-Type", "text/html; charset=utf-8")
		w.Write(indexHTML)
	}))
	http.HandleFunc("/api/status", app.blockPublicMiddleware(app.handleStatus))
	http.HandleFunc("/api/toggle", app.blockPublicMiddleware(app.handleToggle))
	http.HandleFunc("/api/history", app.blockPublicMiddleware(app.handleHistory))
	http.HandleFunc("/api/log_dates", app.blockPublicMiddleware(app.handleLogDates))
	http.HandleFunc("/api/logs", app.blockPublicMiddleware(app.handleLogs))
	http.HandleFunc("/api/config", app.blockPublicMiddleware(app.handleConfig))
	http.HandleFunc("/api/test_url", app.blockPublicMiddleware(app.handleTestURL))
	http.HandleFunc("/api/restore_url", app.blockPublicMiddleware(app.handleRestoreURL))
	http.HandleFunc("/api/restore_all_urls", app.blockPublicMiddleware(app.handleRestoreAllURLs))

	http.HandleFunc("/vendor/chart.umd.js", app.blockPublicMiddleware(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/javascript; charset=utf-8")
		w.Header().Set("Cache-Control", "public, max-age=604800")
		w.Write(chartJS)
	}))

	http.HandleFunc("/icons/", app.blockPublicMiddleware(func(w http.ResponseWriter, r *http.Request) {
		name := strings.TrimPrefix(r.URL.Path, "/icons/")
		if name == "" || strings.Contains(name, "..") || strings.Contains(name, "/") {
			http.NotFound(w, r); return
		}
		data, err := iconsFS.ReadFile("icons/" + name)
		if err != nil { http.NotFound(w, r); return }
		ct := "image/svg+xml"
		if strings.HasSuffix(name, ".png") { ct = "image/png" }
		if strings.HasSuffix(name, ".jpg") || strings.HasSuffix(name, ".jpeg") { ct = "image/jpeg" }
		w.Header().Set("Content-Type", ct)
		w.Header().Set("Cache-Control", "public, max-age=3600")
		w.Write(data)
	}))

	go func() {
		c := make(chan os.Signal, 1)
		signal.Notify(c, syscall.SIGINT, syscall.SIGTERM)
		<-c
		fmt.Println("\n正在保存数据...")
		app.isRunning.Store(false)
		app.shouldStop.Store(true)
		app.mu.Lock()
		app.cancelDownloadLocked(errUserStop)
		app.flushProgress()
		delta := app.bytesAccumulator.Swap(0)
		app.stats.TodayBytes += delta
		app.addLog("收到退出信号，正在保存")
		app.saveConfig()
		app.saveStats()
		app.closeLogFile()
		app.mu.Unlock()
		app.signalRecoveryWake()
		app.signalSleepWake()
		os.Exit(0)
	}()

	port := "8080"
	if len(os.Args) > 1 { port = os.Args[1] }
	fmt.Printf("DownOnly 已启动 → http://0.0.0.0:%s\n", port)
	srv := &http.Server{
		Addr:         "0.0.0.0:" + port,
		ReadTimeout:  15 * time.Second,
		WriteTimeout: 0, // 下载接口需要长时间写入
		IdleTimeout:  120 * time.Second,
	}
	log.Fatal(srv.ListenAndServe())
}