import Coverage.FirstFork
import Coverage.FlameAdvance
import Coverage.FlameLimit
import Coverage.MeterBridge
import Coverage.MeterDual
import Coverage.MeterFree
import Coverage.MeterHalf
import Coverage.MeterHalt
import Coverage.MeterLarge
import Coverage.MeterLast
import Coverage.MeterLate
import Coverage.MeterLeast
import Coverage.MeterLong
import Coverage.MeterOrder
import Coverage.MeterOut
import Coverage.MeterPrice
import Coverage.MeterRoof
import Coverage.MeterSeed
import Coverage.MeterSix
import Coverage.MeterSplit
import Coverage.PeelBan
import Coverage.PeelCut
import Coverage.PeelDual
import Coverage.PeelOne
import Coverage.PeelPay
import Coverage.PeelRun
import Coverage.PeelStep
import Coverage.TorchBan
import Coverage.TorchCover
import Coverage.TorchFork
import Coverage.TorchJoin
import Coverage.TorchLink
import Coverage.TorchOdd
import Coverage.TorchPair
import Coverage.TorchSeeds
import Coverage.TorchStep
import Coverage.TorchWalk
import Coverage.TrioClockOrder
import Coverage.TrioFlareCover
import Coverage.TrioFlarePair
import Coverage.TrioFlarePrice
import Coverage.TrioFlareSeed
import Coverage.TrioFlowRoot
import Coverage.TrioRatioMeter
import Coverage.TrioRatioOdd
import Coverage.TrioRatioSeed
import Coverage.TrioRatioTotal
import Coverage.TrioRollSeed
import Coverage.TrioTailPair
import Coverage.TrioTailTrace
/-!
# report.md §15 shortest clock to one (Meter, Peel, Flame, Torch, Ratio)

Wrapper added by the T289 audit (2026-12-28); it adds no declarations. Audits covered:
MeterClosed, MeterFlowClosed, PeelClosed, FlameClosed, TorchClosed, RatioDeckClosed.
67 declarations (all newly closed nodes of these audits).
-/
#print axioms Coverage.Direct.flame_advance
#print axioms Coverage.Direct.flame_limit
#print axioms Coverage.GcdAttack.Trio.flare_adjacent
#print axioms Coverage.GcdAttack.Trio.flare_branch
#print axioms Coverage.GcdAttack.Trio.flare_cover
#print axioms Coverage.GcdAttack.Trio.flare_cover_branch
#print axioms Coverage.GcdAttack.Trio.flare_pair
#print axioms Coverage.GcdAttack.Trio.flare_price
#print axioms Coverage.GcdAttack.Trio.flare_strict
#print axioms Coverage.GcdAttack.Trio.flare_strict_branch
#print axioms Coverage.GcdAttack.Trio.flare_two
#print axioms Coverage.GcdAttack.Trio.flare_zero
#print axioms Coverage.GcdAttack.Trio.tail_repeat
#print axioms Coverage.GcdAttack.Trio.tail_trace
#print axioms Coverage.GcdAttack.Trio.tall_trace
#print axioms Coverage.Direct.meter_bridge
#print axioms Coverage.Direct.meter_free
#print axioms Coverage.Direct.meter_half
#print axioms Coverage.Direct.meter_large
#print axioms Coverage.Direct.meter_late
#print axioms Coverage.Direct.meter_least
#print axioms Coverage.Direct.meter_order
#print axioms Coverage.Direct.meter_out
#print axioms Coverage.Direct.meter_price
#print axioms Coverage.Direct.meter_seed
#print axioms Coverage.Direct.meter_six
#print axioms Coverage.Direct.meter_split
#print axioms Coverage.Direct.meter_dual
#print axioms Coverage.Direct.meter_halt
#print axioms Coverage.Direct.meter_last
#print axioms Coverage.Direct.meter_long
#print axioms Coverage.Direct.meter_roof
#print axioms Coverage.GcdAttack.Trio.RollHit.trans
#print axioms Coverage.GcdAttack.Trio.flow_first
#print axioms Coverage.Direct.peel_ban
#print axioms Coverage.Direct.peel_cut
#print axioms Coverage.Direct.peel_dual
#print axioms Coverage.Direct.peel_one
#print axioms Coverage.Direct.peel_pay
#print axioms Coverage.Direct.peel_run
#print axioms Coverage.Direct.peel_step
#print axioms Coverage.GcdAttack.Trio.FlowBridge.prepend
#print axioms Coverage.GcdAttack.Trio.meter_ratio
#print axioms Coverage.GcdAttack.Trio.meter_ratio_exact
#print axioms Coverage.GcdAttack.Trio.meter_ratio_price
#print axioms Coverage.GcdAttack.Trio.meter_ratio_two
#print axioms Coverage.GcdAttack.Trio.ratio_five
#print axioms Coverage.GcdAttack.Trio.ratio_flip
#print axioms Coverage.GcdAttack.Trio.ratio_large
#print axioms Coverage.GcdAttack.Trio.ratio_one
#print axioms Coverage.GcdAttack.Trio.ratio_reduce
#print axioms Coverage.GcdAttack.Trio.ratio_seven
#print axioms Coverage.GcdAttack.Trio.ratio_stay
#print axioms Coverage.GcdAttack.Trio.ratio_total
#print axioms Coverage.GcdAttack.Trio.ratio_two
#print axioms Coverage.Direct.first_even
#print axioms Coverage.Direct.torch_ban
#print axioms Coverage.Direct.torch_cover
#print axioms Coverage.Direct.torch_fork
#print axioms Coverage.Direct.torch_join
#print axioms Coverage.Direct.torch_link
#print axioms Coverage.Direct.torch_odd
#print axioms Coverage.Direct.torch_pair
#print axioms Coverage.Direct.torch_seeds
#print axioms Coverage.Direct.torch_step
#print axioms Coverage.Direct.torch_walk
#print axioms Coverage.GcdAttack.Trio.flow_order_even
