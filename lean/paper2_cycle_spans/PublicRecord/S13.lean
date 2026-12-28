import Coverage.Protect
import Coverage.SevenFork
import Coverage.ShadowLane
import Coverage.ShadowPay
import Coverage.ShadowRows
import Coverage.ShadowVisit
import Coverage.SpanBasis
import Coverage.SpanBoth
import Coverage.SpanCheck
import Coverage.SpanClass
import Coverage.SpanEven
import Coverage.SpanFive
import Coverage.SpanHit
import Coverage.SpanNext
import Coverage.SpanOdd
import Coverage.SpanSeed
import Coverage.SpanSeven
import Coverage.SpanSmall
import Coverage.SpanTen
import Coverage.SpanUnit
import Coverage.SwingFilter
import Coverage.SwingFirst
import Coverage.SwingGuard
import Coverage.SwingHit
import Coverage.SwingPivot
import Coverage.SwingPlus
import Coverage.SwingResidue
import Coverage.SwingSecond
import Coverage.YardBound
import Coverage.YardDirect
import Coverage.YardFork
import Coverage.YardHit
import Coverage.YardOffset
import Coverage.YardPrice
import Coverage.YardPrune
import Coverage.YardShort
import Coverage.YardToll
import Coverage.YardVisit
/-!
# report.md §13 true sources and second forks (Yard, Swing, Span)

Wrapper added by the T289 audit (2026-12-28); it adds no declarations. Audits covered:
YardClosed, SwingClosed, SpanClosed.
52 declarations (all newly closed nodes of these audits).
-/
#print axioms Coverage.Direct.span_basis
#print axioms Coverage.Direct.span_both
#print axioms Coverage.Direct.span_check
#print axioms Coverage.Direct.span_class
#print axioms Coverage.Direct.span_even
#print axioms Coverage.Direct.span_five
#print axioms Coverage.Direct.span_hit
#print axioms Coverage.Direct.span_next
#print axioms Coverage.Direct.span_odd
#print axioms Coverage.Direct.span_seed
#print axioms Coverage.Direct.span_seven
#print axioms Coverage.Direct.span_small
#print axioms Coverage.Direct.span_ten
#print axioms Coverage.Direct.span_unit
#print axioms Coverage.Direct.swing_filter
#print axioms Coverage.Direct.swing_first
#print axioms Coverage.Direct.swing_guard
#print axioms Coverage.Direct.swing_hit
#print axioms Coverage.Direct.swing_pivot
#print axioms Coverage.Direct.swing_plus
#print axioms Coverage.Direct.swing_residue
#print axioms Coverage.Direct.swing_second
#print axioms Coverage.Direct.seven_block
#print axioms Coverage.Direct.yard_bound
#print axioms Coverage.Direct.yard_direct
#print axioms Coverage.Direct.yard_fork
#print axioms Coverage.Direct.yard_hit
#print axioms Coverage.Direct.yard_offset
#print axioms Coverage.Direct.yard_price
#print axioms Coverage.Direct.yard_prune
#print axioms Coverage.Direct.yard_short
#print axioms Coverage.Direct.yard_toll
#print axioms Coverage.Direct.yard_visit
#print axioms Coverage.Guard.climb
#print axioms Coverage.RayAttack.Runaway.pay_lift
#print axioms Coverage.RayAttack.Runaway.run_shadow_gate
#print axioms Coverage.RayAttack.Runaway.run_shadow_lane
#print axioms Coverage.RayAttack.Runaway.run_shadow_leg
#print axioms Coverage.RayAttack.Runaway.run_shadow_loop
#print axioms Coverage.RayAttack.Runaway.shadow_alt
#print axioms Coverage.RayAttack.Runaway.shadow_alt_nine
#print axioms Coverage.RayAttack.Runaway.shadow_drop
#print axioms Coverage.RayAttack.Runaway.shadow_gates
#print axioms Coverage.RayAttack.Runaway.shadow_loops
#print axioms Coverage.RayAttack.Runaway.shadow_pay
#print axioms Coverage.RayAttack.Runaway.shadow_roll
#print axioms Coverage.RayAttack.Runaway.shadow_seven_eleven
#print axioms Coverage.RayAttack.Runaway.shadow_seven_seventeen
#print axioms Coverage.RayAttack.Runaway.shadow_seven_twelve
#print axioms Coverage.RayAttack.Runaway.shadow_source
#print axioms Coverage.RayAttack.Runaway.shadow_split
#print axioms Coverage.RayAttack.Runaway.shadow_visit
