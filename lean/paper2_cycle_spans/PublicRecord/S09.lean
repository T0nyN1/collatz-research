import Coverage.GateArms
import Coverage.GateFull
import Coverage.GateLate
import Coverage.GateLeast
import Coverage.GateLift
import Coverage.SpurBudget
import Coverage.SpurEven
import Coverage.SpurLate
import Coverage.SpurLeast
import Coverage.SpurOdd
import Coverage.SpurResolve
import Coverage.SpurResult
import Coverage.SpurSource
import Coverage.SpurStrip
import Coverage.SpurThin
import Coverage.TrioPeakExit
import Coverage.TrioPeakPaid
import Coverage.TrioPeakPath
import Coverage.TrioPeakRise
import Coverage.TrioPeakRow
import Coverage.TrioPeakTable
/-!
# report.md §9 exits after long 110 segments

Wrapper added by the T289 audit (2026-12-28); it adds no declarations. Audits covered:
PeakLabClosed, SpurClosed.
38 declarations (all newly closed nodes of these audits).
-/
#print axioms Coverage.Direct.gate_arms
#print axioms Coverage.Direct.gate_full
#print axioms Coverage.Direct.gate_late
#print axioms Coverage.Direct.gate_least
#print axioms Coverage.Direct.gate_lift
#print axioms Coverage.GcdAttack.Trio.PeakPath.view
#print axioms Coverage.GcdAttack.Trio.PeakRow.step
#print axioms Coverage.GcdAttack.Trio.peak_avoid
#print axioms Coverage.GcdAttack.Trio.peak_boost
#print axioms Coverage.GcdAttack.Trio.peak_bridge
#print axioms Coverage.GcdAttack.Trio.peak_drop
#print axioms Coverage.GcdAttack.Trio.peak_external_stop
#print axioms Coverage.GcdAttack.Trio.peak_gate
#print axioms Coverage.GcdAttack.Trio.peak_gate_forbidden
#print axioms Coverage.GcdAttack.Trio.peak_gate_merge
#print axioms Coverage.GcdAttack.Trio.peak_gate_odd
#print axioms Coverage.GcdAttack.Trio.peak_high_gate_one
#print axioms Coverage.GcdAttack.Trio.peak_horizon
#print axioms Coverage.GcdAttack.Trio.peak_late
#print axioms Coverage.GcdAttack.Trio.peak_late_horizon
#print axioms Coverage.GcdAttack.Trio.peak_low_gate
#print axioms Coverage.GcdAttack.Trio.peak_low_two
#print axioms Coverage.GcdAttack.Trio.peak_paid
#print axioms Coverage.GcdAttack.Trio.peak_rise
#print axioms Coverage.GcdAttack.Trio.peak_route
#print axioms Coverage.GcdAttack.Trio.peak_source
#print axioms Coverage.GcdAttack.Trio.peak_stop
#print axioms Coverage.GcdAttack.Trio.peak_stretch
#print axioms Coverage.Direct.spur_budget
#print axioms Coverage.Direct.spur_even
#print axioms Coverage.Direct.spur_late
#print axioms Coverage.Direct.spur_least
#print axioms Coverage.Direct.spur_odd
#print axioms Coverage.Direct.spur_resolve
#print axioms Coverage.Direct.spur_result
#print axioms Coverage.Direct.spur_source
#print axioms Coverage.Direct.spur_strip
#print axioms Coverage.Direct.spur_thin
