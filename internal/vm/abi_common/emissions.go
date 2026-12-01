package abi_common

import (
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
)

// Canonical epoch timing and reward schedule constants (spec/06 §1.1, §1.3).
const (
	SecsInDay                   uint64 = 86_400
	RewardTickDurationInEpochs  uint64 = 30
	MomentumsPerEpoch           uint64 = 8_640
	UpdateMinMomentumHeightDiff uint64 = 300
	EpochUpdateGracePeriodSec   int64  = 3_600
	MaxRewardEpochsPerCall             = 50
)

// NetworkZnnRewardConfig holds the exact 11-entry Alphanet ZNN epoch emission
// schedule in smallest units (10^-8 ZNN). Ticks >= 10 stay at entry 10 forever
// (spec/06 §1.1).
var NetworkZnnRewardConfig = [11]common.Uint256{
	common.FromUint64(1_440_000_000_000), // Tick 0  (e =   0.. 29): 14,400 ZNN
	common.FromUint64(864_000_000_000),   // Tick 1  (e =  30.. 59):  8,640 ZNN
	common.FromUint64(720_000_000_000),   // Tick 2  (e =  60.. 89):  7,200 ZNN
	common.FromUint64(1_008_000_000_000), // Tick 3  (e =  90..119): 10,080 ZNN
	common.FromUint64(720_000_000_000),   // Tick 4  (e = 120..149):  7,200 ZNN
	common.FromUint64(576_000_000_000),   // Tick 5  (e = 150..179):  5,760 ZNN
	common.FromUint64(1_008_000_000_000), // Tick 6  (e = 180..209): 10,080 ZNN
	common.FromUint64(576_000_000_000),   // Tick 7  (e = 210..239):  5,760 ZNN
	common.FromUint64(432_000_000_000),   // Tick 8  (e = 240..269):  4,320 ZNN
	common.FromUint64(1_008_000_000_000), // Tick 9  (e = 270..299): 10,080 ZNN
	common.FromUint64(432_000_000_000),   // Tick >=10 (e >= 300):    4,320 ZNN
}

// NetworkQsrRewardConfig holds the exact 8-entry Alphanet QSR epoch emission
// schedule in smallest units (10^-8 QSR). Ticks >= 7 stay at entry 7 forever
// (spec/06 §1.1).
var NetworkQsrRewardConfig = [8]common.Uint256{
	common.FromUint64(2_000_000_000_000), // Tick 0 (e =   0.. 29): 20,000 QSR
	common.FromUint64(2_000_000_000_000), // Tick 1 (e =  30.. 59): 20,000 QSR
	common.FromUint64(2_000_000_000_000), // Tick 2 (e =  60.. 89): 20,000 QSR
	common.FromUint64(2_000_000_000_000), // Tick 3 (e =  90..119): 20,000 QSR
	common.FromUint64(1_500_000_000_000), // Tick 4 (e = 120..149): 15,000 QSR
	common.FromUint64(1_500_000_000_000), // Tick 5 (e = 150..179): 15,000 QSR
	common.FromUint64(1_500_000_000_000), // Tick 6 (e = 180..209): 15,000 QSR
	common.FromUint64(500_000_000_000),   // Tick >=7 (e >= 210):    5,000 QSR
}

// EpochTicker maps Unix timestamps to 0-indexed daily reward epochs anchored
// at genesisMomentum.Timestamp (T0, spec/06 §1.1).
type EpochTicker struct {
	GenesisTs       int64
	TickDurationSec uint64
}

// NewEpochTicker constructs an EpochTicker anchored at genesisUnix with 86,400s epochs.
func NewEpochTicker(genesisUnix int64) EpochTicker {
	return EpochTicker{
		GenesisTs:       genesisUnix,
		TickDurationSec: SecsInDay,
	}
}

// NewEpochTickerFromParams constructs an EpochTicker from ProtocolParams.
func NewEpochTickerFromParams(params *common.ProtocolParams) EpochTicker {
	if params == nil {
		return NewEpochTicker(0)
	}
	cfg := params.Config()
	dur := cfg.EpochDurationSec
	if dur == 0 {
		dur = SecsInDay
	}
	return EpochTicker{
		GenesisTs:       cfg.GenesisTimestampSec,
		TickDurationSec: dur,
	}
}

func (et EpochTicker) duration() uint64 {
	if et.TickDurationSec == 0 {
		return SecsInDay
	}
	return et.TickDurationSec
}

// ToTick returns 0 if t <= T0, else floor((t - T0) / TickDurationSec) (spec/06 §1.1).
func (et EpochTicker) ToTick(t time.Time) uint64 {
	return et.ToTickUnix(t.Unix())
}

// ToTickUnix returns 0 if tsUnix <= GenesisTs, else floor((tsUnix - GenesisTs) / TickDurationSec).
func (et EpochTicker) ToTickUnix(tsUnix int64) uint64 {
	if tsUnix <= et.GenesisTs {
		return 0
	}
	return uint64(tsUnix-et.GenesisTs) / et.duration()
}

// ToTime returns the half-open UTC [start, end) time interval for epoch:
// [T0 + duration*epoch, T0 + duration*(epoch+1)).
func (et EpochTicker) ToTime(epoch uint64) (start, end time.Time) {
	s, e := et.ToTimeUnix(epoch)
	return time.Unix(s, 0).UTC(), time.Unix(e, 0).UTC()
}

// ToTimeUnix returns the half-open Unix timestamp interval [startUnix, endUnix) for epoch.
func (et EpochTicker) ToTimeUnix(epoch uint64) (startUnix, endUnix int64) {
	d := et.duration()
	startUnix = et.GenesisTs + int64(epoch*d)
	endUnix = et.GenesisTs + int64((epoch+1)*d)
	return startUnix, endUnix
}

// ZnnRewardForEpoch returns total network ZNN emission for epoch e (spec/06 §1.1).
func ZnnRewardForEpoch(epoch uint64) common.Uint256 {
	tick := epoch / RewardTickDurationInEpochs
	last := uint64(len(NetworkZnnRewardConfig) - 1)
	if tick > last {
		tick = last
	}
	return NetworkZnnRewardConfig[tick]
}

// QsrRewardForEpoch returns total network QSR emission for epoch e (spec/06 §1.1).
func QsrRewardForEpoch(epoch uint64) common.Uint256 {
	tick := epoch / RewardTickDurationInEpochs
	last := uint64(len(NetworkQsrRewardConfig) - 1)
	if tick > last {
		tick = last
	}
	return NetworkQsrRewardConfig[tick]
}

// PillarRewardPerMomentum returns (delegationPerMom, producingPerMom) for epoch e
// using exact TruncDiv toward 0 (spec/06 §1.1):
//
//	delegationPerMom = ((ZnnEpoch(e) * 24) / 100) / 8640
//	producingPerMom  = ((ZnnEpoch(e) * 50) / 100) / 8640
func PillarRewardPerMomentum(epoch uint64) (delegationPerMom, producingPerMom common.Uint256) {
	znn := ZnnRewardForEpoch(epoch)
	hundred := common.FromUint64(100)
	moms := common.FromUint64(MomentumsPerEpoch)

	delPool, _ := znn.MulDiv(common.FromUint64(24), hundred)
	delegationPerMom, _, _ = delPool.DivMod(moms)

	prodPool, _ := znn.MulDiv(common.FromUint64(50), hundred)
	producingPerMom, _, _ = prodPool.DivMod(moms)
	return delegationPerMom, producingPerMom
}

// SentinelRewardForEpoch returns (znn, qsr) allocated to SentinelContract for
// epoch e using exact TruncDiv toward 0 (13% ZNN, 25% QSR; spec/06 §1.1).
func SentinelRewardForEpoch(epoch uint64) (znn, qsr common.Uint256) {
	hundred := common.FromUint64(100)
	znn, _ = ZnnRewardForEpoch(epoch).MulDiv(common.FromUint64(13), hundred)
	qsr, _ = QsrRewardForEpoch(epoch).MulDiv(common.FromUint64(25), hundred)
	return znn, qsr
}

// LiquidityRewardForEpoch returns (znn, qsr) allocated to LiquidityContract for
// epoch e using exact TruncDiv toward 0 (13% ZNN, 25% QSR; spec/06 §1.1).
func LiquidityRewardForEpoch(epoch uint64) (znn, qsr common.Uint256) {
	hundred := common.FromUint64(100)
	znn, _ = ZnnRewardForEpoch(epoch).MulDiv(common.FromUint64(13), hundred)
	qsr, _ = QsrRewardForEpoch(epoch).MulDiv(common.FromUint64(25), hundred)
	return znn, qsr
}

// StakeQsrRewardPerEpoch returns QSR allocated to StakeContract for epoch e
// using exact TruncDiv toward 0 (50% QSR; spec/06 §1.1).
func StakeQsrRewardPerEpoch(epoch uint64) common.Uint256 {
	qsr, _ := QsrRewardForEpoch(epoch).MulDiv(common.FromUint64(50), common.FromUint64(100))
	return qsr
}
