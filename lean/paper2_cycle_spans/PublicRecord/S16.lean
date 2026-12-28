import Coverage.BorderBranch
import Coverage.BorderDuo
import Coverage.BorderEven
import Coverage.BorderFold
import Coverage.BorderLeast
import Coverage.BorderPair
import Coverage.BorderPass
import Coverage.BorderRebase
import Coverage.BorderSix
import Coverage.BorderSlide
import Coverage.BorderTail
import Coverage.BorderTwelve
import Coverage.ContactLevel
import Coverage.ContactLimit
import Coverage.ContactOdd
import Coverage.ContactOne
import Coverage.ContactScale
import Coverage.ContactSide
import Coverage.ContactTight
import Coverage.ContactUpper
import Coverage.FlankAdjacent
import Coverage.FlankBack
import Coverage.FlankBan
import Coverage.FlankDown
import Coverage.FlankFar
import Coverage.FlankHighClock
import Coverage.FlankHighCore
import Coverage.FlankHighNear
import Coverage.FlankHighPower
import Coverage.FlankHighThird
import Coverage.FlankLeft
import Coverage.FlankLoan
import Coverage.FlankMove
import Coverage.FlankOdd
import Coverage.FlankPass
import Coverage.FlankPower
import Coverage.FlankRight
import Coverage.FlankSplit
import Coverage.FlankThree
/-!
# report.md §16 adjacent-number exceptions (Flank, Border, Contact, PeakSide)

Wrapper added by the T289 audit (2026-12-28); it adds no declarations. Audits covered:
FlankClosed, BorderClosed, ContactClosed, PeakSideClosed.
49 declarations (all newly closed nodes of these audits).
-/
#print axioms Coverage.Direct.border_branch
#print axioms Coverage.Direct.border_duo
#print axioms Coverage.Direct.border_even
#print axioms Coverage.Direct.border_fold
#print axioms Coverage.Direct.border_least
#print axioms Coverage.Direct.border_pair
#print axioms Coverage.Direct.border_pass
#print axioms Coverage.Direct.border_rebase
#print axioms Coverage.Direct.border_six
#print axioms Coverage.Direct.border_slide
#print axioms Coverage.Direct.border_tail
#print axioms Coverage.Direct.border_twelve
#print axioms Coverage.Direct.contact_level
#print axioms Coverage.Direct.contact_limit
#print axioms Coverage.Direct.contact_odd
#print axioms Coverage.Direct.contact_one
#print axioms Coverage.Direct.contact_scale
#print axioms Coverage.Direct.contact_side
#print axioms Coverage.Direct.contact_tight
#print axioms Coverage.Direct.contact_upper
#print axioms Coverage.Direct.flank_adjacent
#print axioms Coverage.Direct.flank_back
#print axioms Coverage.Direct.flank_ban
#print axioms Coverage.Direct.flank_down
#print axioms Coverage.Direct.flank_far
#print axioms Coverage.Direct.flank_left
#print axioms Coverage.Direct.flank_loan
#print axioms Coverage.Direct.flank_move
#print axioms Coverage.Direct.flank_odd
#print axioms Coverage.Direct.flank_pass
#print axioms Coverage.Direct.flank_power
#print axioms Coverage.Direct.flank_right
#print axioms Coverage.Direct.flank_split
#print axioms Coverage.Direct.flank_three
#print axioms Coverage.CoprimeAttack.FlankHigh.high_alternate
#print axioms Coverage.CoprimeAttack.FlankHigh.high_anchor
#print axioms Coverage.CoprimeAttack.FlankHigh.high_clock
#print axioms Coverage.CoprimeAttack.FlankHigh.high_core
#print axioms Coverage.CoprimeAttack.FlankHigh.high_expose
#print axioms Coverage.CoprimeAttack.FlankHigh.high_gap
#print axioms Coverage.CoprimeAttack.FlankHigh.high_half
#print axioms Coverage.CoprimeAttack.FlankHigh.high_near
#print axioms Coverage.CoprimeAttack.FlankHigh.high_nonzero
#print axioms Coverage.CoprimeAttack.FlankHigh.high_odd_term
#print axioms Coverage.CoprimeAttack.FlankHigh.high_power
#print axioms Coverage.CoprimeAttack.FlankHigh.high_single
#print axioms Coverage.CoprimeAttack.FlankHigh.high_term
#print axioms Coverage.CoprimeAttack.FlankHigh.high_third
#print axioms Coverage.CoprimeAttack.FlankHigh.high_weight
