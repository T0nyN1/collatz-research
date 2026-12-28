import Coverage.SevenBound
import Coverage.SevenDrop
import Coverage.SevenFork
import Coverage.SevenHalf
import Coverage.SevenLadder
import Coverage.SevenLeast
import Coverage.SevenOffset
import Coverage.SevenPrice
import Coverage.SevenPrune
import Coverage.SevenRows
import Coverage.SevenRun
import Coverage.SevenShort
import Coverage.SevenToll
import Coverage.SevenUpper
import Coverage.TrioClockBridge
import Coverage.TrioClockCut
import Coverage.TrioClockDelay
import Coverage.TrioClockOrder
import Coverage.TrioClockTotal
import Coverage.TrioFlowTotal
import Coverage.TrioRollAfter
import Coverage.TrioRollClass
import Coverage.TrioRollFloor
import Coverage.TrioRollLimit
import Coverage.TrioRollNext
import Coverage.TrioRollOdd
import Coverage.TrioRollOne
import Coverage.TrioRollSeed
import Coverage.TrioRollThird
import Coverage.TrioRollTower
import Coverage.TrioStackDirect
import Coverage.TrioStackExit
import Coverage.TrioStackGate
import Coverage.TrioStackMeet
/-!
# report.md §11 minimal parameter on a fixed meeting branch

Wrapper added by the T289 audit (2026-12-28); it adds no declarations. Audits covered:
RollClosed, SevenClosed, RimClosed, FlowDeckClosed.
89 declarations (all newly closed nodes of these audits).
-/
#print axioms Coverage.GcdAttack.Trio.FlowAdvance.clock
#print axioms Coverage.GcdAttack.Trio.FlowAdvance.join
#print axioms Coverage.GcdAttack.Trio.FlowBridge.clock
#print axioms Coverage.GcdAttack.Trio.FlowBridge.hit
#print axioms Coverage.GcdAttack.Trio.FlowBridge.join
#print axioms Coverage.GcdAttack.Trio.FlowOrdered.advance
#print axioms Coverage.GcdAttack.Trio.RollBase.stack_even_exit
#print axioms Coverage.GcdAttack.Trio.RollBase.stack_odd_exit
#print axioms Coverage.GcdAttack.Trio.RollTower.even_gate
#print axioms Coverage.GcdAttack.Trio.RollTower.odd_gate
#print axioms Coverage.GcdAttack.Trio.flow_advance
#print axioms Coverage.GcdAttack.Trio.flow_advance_ordered
#print axioms Coverage.GcdAttack.Trio.flow_order_adj
#print axioms Coverage.GcdAttack.Trio.flow_order_adj_odd
#print axioms Coverage.GcdAttack.Trio.flow_order_adj_split
#print axioms Coverage.GcdAttack.Trio.flow_order_down
#print axioms Coverage.GcdAttack.Trio.flow_order_primary
#print axioms Coverage.GcdAttack.Trio.flow_order_up
#print axioms Coverage.GcdAttack.Trio.flow_total
#print axioms Coverage.GcdAttack.Trio.stack_direct_bare
#print axioms Coverage.GcdAttack.Trio.stack_direct_level
#print axioms Coverage.GcdAttack.Trio.stack_direct_offset
#print axioms Coverage.GcdAttack.Trio.stack_direct_pair
#print axioms Coverage.GcdAttack.Trio.stack_fork
#print axioms Coverage.GcdAttack.Trio.stack_meet_bare
#print axioms Coverage.GcdAttack.Trio.stack_meet_iff
#print axioms Coverage.GcdAttack.Trio.stack_meet_offset
#print axioms Coverage.GcdAttack.Trio.RollBase.half_class
#print axioms Coverage.GcdAttack.Trio.RollBase.half_force
#print axioms Coverage.GcdAttack.Trio.RollBase.limit
#print axioms Coverage.GcdAttack.Trio.RollBase.limit_half
#print axioms Coverage.GcdAttack.Trio.RollBase.limit_scaled
#print axioms Coverage.GcdAttack.Trio.RollBase.no_high_third
#print axioms Coverage.GcdAttack.Trio.RollBase.one_class
#print axioms Coverage.GcdAttack.Trio.RollBase.one_first_exit
#print axioms Coverage.GcdAttack.Trio.RollBase.one_fork
#print axioms Coverage.GcdAttack.Trio.RollBase.one_large
#print axioms Coverage.GcdAttack.Trio.RollBase.one_next
#print axioms Coverage.GcdAttack.Trio.RollBase.one_residue
#print axioms Coverage.GcdAttack.Trio.RollBase.one_short_exit
#print axioms Coverage.GcdAttack.Trio.RollBase.one_tower
#print axioms Coverage.GcdAttack.Trio.RollBase.one_zero_exit
#print axioms Coverage.GcdAttack.Trio.RollBase.third_class
#print axioms Coverage.GcdAttack.Trio.RollBase.third_price
#print axioms Coverage.GcdAttack.Trio.RollLimit.near
#print axioms Coverage.GcdAttack.Trio.RollTower.level
#print axioms Coverage.GcdAttack.Trio.RollTower.residue
#print axioms Coverage.GcdAttack.Trio.roll_even_factor
#print axioms Coverage.GcdAttack.Trio.roll_long_even
#print axioms Coverage.GcdAttack.Trio.roll_odd_triple
#print axioms Coverage.GcdAttack.Trio.roll_one_down
#print axioms Coverage.GcdAttack.Trio.roll_one_return
#print axioms Coverage.GcdAttack.Trio.roll_one_top
#print axioms Coverage.GcdAttack.Trio.roll_reduce_nine
#print axioms Coverage.GcdAttack.Trio.roll_reduce_thirteen
#print axioms Coverage.GcdAttack.Trio.roll_reduce_three
#print axioms Coverage.GcdAttack.Trio.roll_scale_four
#print axioms Coverage.GcdAttack.Trio.roll_short_even
#print axioms Coverage.GcdAttack.Trio.roll_third_hit
#print axioms Coverage.GcdAttack.Trio.RollBase.even_floor
#print axioms Coverage.GcdAttack.Trio.RollBase.floor
#print axioms Coverage.GcdAttack.Trio.RollBase.odd
#print axioms Coverage.GcdAttack.Trio.RollBase.other_floor
#print axioms Coverage.GcdAttack.Trio.RollBase.range
#print axioms Coverage.GcdAttack.Trio.RollBase.source
#print axioms Coverage.GcdAttack.Trio.RollBase.three
#print axioms Coverage.GcdAttack.Trio.RollBase.unit_floor
#print axioms Coverage.GcdAttack.Trio.roll_base
#print axioms Coverage.GcdAttack.Trio.roll_even
#print axioms Coverage.GcdAttack.Trio.roll_low_descent
#print axioms Coverage.GcdAttack.Trio.roll_odd
#print axioms Coverage.GcdAttack.Trio.roll_odd_one
#print axioms Coverage.GcdAttack.Trio.roll_odd_three
#print axioms Coverage.GcdAttack.Trio.roll_price_three
#print axioms Coverage.GcdAttack.Trio.roll_seed
#print axioms Coverage.Direct.seven_bound
#print axioms Coverage.Direct.seven_drop
#print axioms Coverage.Direct.seven_fork
#print axioms Coverage.Direct.seven_half
#print axioms Coverage.Direct.seven_ladder
#print axioms Coverage.Direct.seven_least
#print axioms Coverage.Direct.seven_offset
#print axioms Coverage.Direct.seven_price
#print axioms Coverage.Direct.seven_prune
#print axioms Coverage.Direct.seven_rows
#print axioms Coverage.Direct.seven_run
#print axioms Coverage.Direct.seven_short
#print axioms Coverage.Direct.seven_toll
#print axioms Coverage.Direct.seven_upper
