import Coverage.EndPin
import Coverage.HarmPrefix
import Coverage.HarmCount
import Coverage.HarmRing
import Coverage.EndLayer
import Coverage.EndTotal
import Coverage.EndSweep
import Coverage.EndPoint
import Coverage.EndLimit
import Coverage.EndFixed
import Coverage.EndConstant
import Coverage.EndTail
import Coverage.EndOdd
import Coverage.EndLift
import Coverage.EndRec
import Coverage.EndEvery
import Coverage.EndFull
import Coverage.EndEqual
import Coverage.EndSplitRoot
import Coverage.EndMeetRoot
import Coverage.ApPick
import Coverage.ApStride
import Coverage.ApMove
import Coverage.ApRefine
import Coverage.ApEven
import Coverage.ApPeel
import Coverage.ApHalf
import Coverage.ApDouble
import Coverage.ApBranches
import Coverage.ApWord
import Coverage.ApTranslate
import Coverage.ApBase
import Coverage.ApOrder
import Coverage.ApSpin
import Coverage.ApFixed
import Coverage.ApSeed
import Coverage.ApFan
import Coverage.ApCover
import Coverage.ApUnits
import Coverage.ApSeven
import Coverage.ApPair
import Coverage.ApPatch
import Coverage.ApTwist
import Coverage.ApShift
import Coverage.ApClock
/-!
# Paper 1, Part I: results kept from the harmonic and progression parts

Wrapper file added for the public copy (T307, 2026-12-28); it adds no declarations.
The internal wrappers `Paper1.Harmonic` and `Paper1.Progression` are not part of this copy, because
their import closure contains the formalization of an external positive-lower-density theorem
(used through `back_dense`), which is not distributed. This file imports only the modules whose
declarations do not depend on that formalization; in three of them (`ApPick`, `ApClock`,
`HarmCount`) the import block was pruned (see `T307_PATCHES.diff`); no declaration was changed.
Contents (namespace `Coverage.Shade`):
* `end_*`, `end_pin`, `end_equal`, `end_split_root`, `end_meet_root` : the exponent-1 endpoint
  results; `end_pin`, `end_equal`, `end_split_root`, `end_meet_root` carry the hypothesis
  `BackDensity` (defined in `EndPin.lean`), which this copy does not discharge;
* `harm_prefix`, `harm_count`, `harm_ring` : unconditional counting lemmas;
* `ap_pick` … `ap_shift`, `late`, `late_mono`, `ap_clock` : auxiliary results of the
  arithmetic-progression extension.
Not included: `back_dense`, `harm_equal`, `harm_split_root`, `harm_meet_root`, `harm_count_root`,
`harm_often`, `ap_one`, `ap_flat`, `ap_rigidity`, `ap_split`, `ap_meet`, `ap_often`, `ap_budget`
(and the other declarations of the files containing them).
-/
#print axioms Coverage.Shade.Preserved.basic
#print axioms Coverage.Shade.Preserved.unit
#print axioms Coverage.Shade.harm_prefix
#print axioms Coverage.Shade.harm_count
#print axioms Coverage.Shade.harm_ring
#print axioms Coverage.Shade.end_layer
#print axioms Coverage.Shade.end_total
#print axioms Coverage.Shade.end_sweep
#print axioms Coverage.Shade.end_point
#print axioms Coverage.Shade.end_limit
#print axioms Coverage.Shade.end_fixed
#print axioms Coverage.Shade.end_constant
#print axioms Coverage.Shade.end_tail
#print axioms Coverage.Shade.end_odd
#print axioms Coverage.Shade.end_lift
#print axioms Coverage.Shade.end_rec
#print axioms Coverage.Shade.end_every
#print axioms Coverage.Shade.end_full
#print axioms Coverage.Shade.end_pin
#print axioms Coverage.Shade.end_equal
#print axioms Coverage.Shade.end_split_root
#print axioms Coverage.Shade.end_meet_root
#print axioms Coverage.Shade.ap_pick
#print axioms Coverage.Shade.ap_stride
#print axioms Coverage.Shade.ap_move
#print axioms Coverage.Shade.ap_refine
#print axioms Coverage.Shade.ap_even
#print axioms Coverage.Shade.ap_peel
#print axioms Coverage.Shade.ap_half
#print axioms Coverage.Shade.ap_double
#print axioms Coverage.Shade.ap_branches
#print axioms Coverage.Shade.ap_word
#print axioms Coverage.Shade.ap_translate
#print axioms Coverage.Shade.ap_base
#print axioms Coverage.Shade.ap_order
#print axioms Coverage.Shade.ap_spin
#print axioms Coverage.Shade.ap_fixed
#print axioms Coverage.Shade.ap_seed
#print axioms Coverage.Shade.ap_fan
#print axioms Coverage.Shade.ap_cover
#print axioms Coverage.Shade.ap_units
#print axioms Coverage.Shade.ap_seven
#print axioms Coverage.Shade.ap_pair
#print axioms Coverage.Shade.ap_patch
#print axioms Coverage.Shade.ap_twist
#print axioms Coverage.Shade.ap_shift
#print axioms Coverage.Shade.late
#print axioms Coverage.Shade.late_mono
#print axioms Coverage.Shade.ap_clock
