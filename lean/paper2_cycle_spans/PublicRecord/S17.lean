import Coverage.BlazeTail
import Coverage.BlazeTrim
import Coverage.HingeA
import Coverage.HingeBack
import Coverage.HingeBranch
import Coverage.HingeEast
import Coverage.HingeFork
import Coverage.HingeGate
import Coverage.HingeH
import Coverage.HingeLimit
import Coverage.HingeMirror
import Coverage.HingeMove
import Coverage.HingeOther
import Coverage.HingeSplit
import Coverage.HingeWalk
import Coverage.HingeWest
import Coverage.HingeZ
import Coverage.HingeZone
import Coverage.PivotBound
import Coverage.PivotClose
import Coverage.PivotCore
import Coverage.PivotFactor
import Coverage.PivotPay
import Coverage.PivotPrice
import Coverage.PivotShift
import Coverage.RecutAvoid
import Coverage.RecutFirst
import Coverage.RecutHigh
import Coverage.RecutHigher
import Coverage.RecutLand
import Coverage.RecutLow
import Coverage.RecutLower
import Coverage.RecutPay
import Coverage.RecutPick
import Coverage.RecutPrice
import Coverage.RecutSecond
import Coverage.RecutStart
import Coverage.RecutStop
import Coverage.TrioFlareWide
/-!
# report.md §17 adjacent large end four times an odd number (Recut, Blaze, Pivot, Hinge)

Wrapper added by the T289 audit (2026-12-28); it adds no declarations. Audits covered:
RecutClosed, BlazeClosed, PivotClosed, HingeClosed.
44 declarations (all newly closed nodes of these audits).
-/
#print axioms Coverage.Direct.blaze_tail
#print axioms Coverage.Direct.blaze_trim
#print axioms Coverage.GcdAttack.Trio.flare_four
#print axioms Coverage.GcdAttack.Trio.flare_four_adjacent
#print axioms Coverage.GcdAttack.Trio.flare_gain
#print axioms Coverage.GcdAttack.Trio.flare_nine
#print axioms Coverage.GcdAttack.Trio.flare_nine_adjacent
#print axioms Coverage.GcdAttack.Trio.flare_wide
#print axioms Coverage.Direct.hinge_a
#print axioms Coverage.Direct.hinge_back
#print axioms Coverage.Direct.hinge_branch
#print axioms Coverage.Direct.hinge_east
#print axioms Coverage.Direct.hinge_fork
#print axioms Coverage.Direct.hinge_gate
#print axioms Coverage.Direct.hinge_h
#print axioms Coverage.Direct.hinge_limit
#print axioms Coverage.Direct.hinge_mirror
#print axioms Coverage.Direct.hinge_move
#print axioms Coverage.Direct.hinge_other
#print axioms Coverage.Direct.hinge_split
#print axioms Coverage.Direct.hinge_walk
#print axioms Coverage.Direct.hinge_west
#print axioms Coverage.Direct.hinge_z
#print axioms Coverage.Direct.hinge_zone
#print axioms Coverage.Direct.pivot_bound
#print axioms Coverage.Direct.pivot_close
#print axioms Coverage.Direct.pivot_core
#print axioms Coverage.Direct.pivot_factor
#print axioms Coverage.Direct.pivot_pay
#print axioms Coverage.Direct.pivot_price
#print axioms Coverage.Direct.pivot_shift
#print axioms Coverage.Direct.recut_avoid
#print axioms Coverage.Direct.recut_first
#print axioms Coverage.Direct.recut_high
#print axioms Coverage.Direct.recut_higher
#print axioms Coverage.Direct.recut_land
#print axioms Coverage.Direct.recut_low
#print axioms Coverage.Direct.recut_lower
#print axioms Coverage.Direct.recut_pay
#print axioms Coverage.Direct.recut_pick
#print axioms Coverage.Direct.recut_price
#print axioms Coverage.Direct.recut_second
#print axioms Coverage.Direct.recut_start
#print axioms Coverage.Direct.recut_stop
