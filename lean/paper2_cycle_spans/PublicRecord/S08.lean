import Coverage.ArcSeparation
import Coverage.ElevenCap
import Coverage.ElevenEncode
import Coverage.ElevenForce
import Coverage.ElevenGroup
import Coverage.ElevenLeave
import Coverage.ElevenLine
import Coverage.ElevenMatch
import Coverage.ElevenNext
import Coverage.ElevenOrder
import Coverage.ElevenReturn
import Coverage.ElevenShort
import Coverage.ElevenStop
import Coverage.ElevenVisit
import Coverage.ExtFourAnchor
import Coverage.ExtFourCount
import Coverage.ExtFourExit
import Coverage.ExtFourFork
import Coverage.ExtFourFrequent
import Coverage.ExtFourLoop
import Coverage.ExtFourOrder
import Coverage.ExtFourPower
import Coverage.ExtFourRank
import Coverage.ExtFourReturn
import Coverage.ExtFourScale
import Coverage.ExtFourStart
import Coverage.ExtFourTight
import Coverage.ExtFourWidth
import Coverage.FourthAnchorCover
import Coverage.FourthAnchorEscape
import Coverage.FourthAnchorOne
import Coverage.FourthAnchorRange
import Coverage.FourthAnchorSieve
import Coverage.FourthAnchorTable
import Coverage.FourthAnchorWord
import Coverage.FourthCount
import Coverage.FourthCurve
import Coverage.FourthDigits
import Coverage.FourthGap
import Coverage.FourthLabel
import Coverage.FourthLimit
import Coverage.FourthMass
import Coverage.FourthPowerEscape
import Coverage.FourthPowerRatio
import Coverage.FourthPowerScale
import Coverage.FourthPowerWidth
import Coverage.FourthRank
import Coverage.FourthTightChoice
import Coverage.FourthTightCost
import Coverage.FourthTightData
import Coverage.FourthTightEscape
import Coverage.FourthTightExtract
import Coverage.FourthTightFreeze
import Coverage.FourthTightHuge
import Coverage.FourthTightLCM
import Coverage.FourthTightPath
import Coverage.FourthTightSlope
import Coverage.FourthTightTable
import Coverage.FourthTightWord
import Coverage.FourthWidth
import Coverage.FourthWords
import Coverage.LeastDoor
import Coverage.LowClock
import Coverage.LowCount
import Coverage.LowDoor
import Coverage.LowDoorFork
import Coverage.LowExtrema
import Coverage.LowGapImpossible
import Coverage.LowGapLaw
import Coverage.LowLeave
import Coverage.LowNoLap
import Coverage.LowNoRepeat
import Coverage.LowOrder
import Coverage.LowSplit
import Coverage.LowSum
import Coverage.LowTime
import Coverage.RangeBoard
import Coverage.RangeExit
import Coverage.RangeFork
import Coverage.RangeFrequent
import Coverage.RangeLoop
import Coverage.RangeOrder
import Coverage.RangeReturn
import Coverage.RangeStartPoint
import Coverage.RangeStop
import Coverage.RangeWidth
import Coverage.ReverseFan
import Coverage.ReverseFour
import Coverage.ThirdCut
import Coverage.ThirdEscape
import Coverage.ThirdHeight
import Coverage.ThirdLeast
import Coverage.ThirdLoop
import Coverage.ThirdOrder
import Coverage.ThirdSpan
import Coverage.TrioBlock
import Coverage.TrioCell
import Coverage.TrioChoice
import Coverage.TrioCost
import Coverage.TrioCountEnergy
import Coverage.TrioCountLetters
import Coverage.TrioCountSplit
import Coverage.TrioData
import Coverage.TrioDiv
import Coverage.TrioExtract
import Coverage.TrioFinite
import Coverage.TrioHeight
import Coverage.TrioHuge
import Coverage.TrioLCM
import Coverage.TrioMean
import Coverage.TrioParams
import Coverage.TrioPattern
import Coverage.TrioQuiet
import Coverage.TrioRepeat
import Coverage.TrioRingBlocks
import Coverage.TrioRingExit
import Coverage.TrioRingPulse
import Coverage.TrioRingRate
import Coverage.TrioRingWord
import Coverage.TrioShape
import Coverage.TrioSignal
import Coverage.TrioStop
import Coverage.TrioTable
import Coverage.TrioTriple
import Coverage.TrioUnit
import Coverage.TrioWord
import Coverage.TrioZero
/-!
# report.md §8 same threshold: low band, thirds, eleven gaps, quarter anchor

Wrapper added by the T289 audit (2026-12-28); it adds no declarations. Audits covered:
LowRankClosed, LowLapClosed, LowDoorClosed, ThirdClosed, ThirdSpanClosed, TrioClosed, TrioPathClosed, TrioMixClosed, TrioCloseClosed, RangeClosed, RangeExitClosed, TightSignalClosed, RingNineClosed, ElevenClosed, AnchorFourClosed, ExtFourClosed.
173 declarations (all newly closed nodes of these audits).
-/
#print axioms Coverage.CoprimeAttack.Fourth.allowed
#print axioms Coverage.CoprimeAttack.Fourth.anchor_bound
#print axioms Coverage.CoprimeAttack.Fourth.anchor_cover
#print axioms Coverage.CoprimeAttack.Fourth.anchor_escape
#print axioms Coverage.CoprimeAttack.Fourth.anchor_interval
#print axioms Coverage.CoprimeAttack.Fourth.anchor_loop
#print axioms Coverage.CoprimeAttack.Fourth.anchor_one
#print axioms Coverage.CoprimeAttack.Fourth.anchor_peak
#print axioms Coverage.CoprimeAttack.Fourth.anchor_sieve_false
#print axioms Coverage.CoprimeAttack.Fourth.anchor_table
#print axioms Coverage.CoprimeAttack.Fourth.anchor_width
#print axioms Coverage.CoprimeAttack.Fourth.choose_stage
#print axioms Coverage.CoprimeAttack.Fourth.curve_small
#print axioms Coverage.CoprimeAttack.Fourth.fourth_limit
#print axioms Coverage.CoprimeAttack.Fourth.fourth_power_width
#print axioms Coverage.CoprimeAttack.Fourth.fourth_ratio
#print axioms Coverage.CoprimeAttack.Fourth.next_half
#print axioms Coverage.CoprimeAttack.Fourth.offset_dvd
#print axioms Coverage.CoprimeAttack.Fourth.pell_bound
#print axioms Coverage.CoprimeAttack.Fourth.power_loop
#print axioms Coverage.CoprimeAttack.Fourth.power_ratio
#print axioms Coverage.CoprimeAttack.Fourth.stage_gain
#print axioms Coverage.CoprimeAttack.Fourth.stage_room
#print axioms Coverage.CoprimeAttack.Fourth.track_back
#print axioms Coverage.CoprimeAttack.Fourth.width_delta
#print axioms Coverage.CoprimeAttack.Fourth.width_upper
#print axioms Coverage.CoprimeAttack.Fourth.word_card
#print axioms Coverage.Direct.arc_det
#print axioms Coverage.RayAttack.Large.delta_bound
#print axioms Coverage.RayAttack.Large.windows
#print axioms Coverage.Direct.eleven_cap
#print axioms Coverage.Direct.eleven_encode
#print axioms Coverage.Direct.eleven_force
#print axioms Coverage.Direct.eleven_group
#print axioms Coverage.Direct.eleven_leave
#print axioms Coverage.Direct.eleven_line
#print axioms Coverage.Direct.eleven_match
#print axioms Coverage.Direct.eleven_next
#print axioms Coverage.Direct.eleven_order
#print axioms Coverage.Direct.eleven_return
#print axioms Coverage.Direct.eleven_short
#print axioms Coverage.Direct.eleven_stop
#print axioms Coverage.Direct.eleven_visit
#print axioms Coverage.Direct.ext_four_anchor
#print axioms Coverage.Direct.ext_four_data
#print axioms Coverage.Direct.ext_four_exit
#print axioms Coverage.Direct.ext_four_fork
#print axioms Coverage.Direct.ext_four_frequent
#print axioms Coverage.Direct.ext_four_loop
#print axioms Coverage.Direct.ext_four_order
#print axioms Coverage.Direct.ext_four_power
#print axioms Coverage.Direct.ext_four_start
#print axioms Coverage.Direct.ext_four_tight
#print axioms Coverage.Direct.ext_four_width
#print axioms Coverage.RayAttack.Large.Wide.delay_return
#print axioms Coverage.RayAttack.Large.Wide.score_band
#print axioms Coverage.RayAttack.Large.Wide.total_cost
#print axioms Coverage.RayAttack.Large.trio_subhalf
#print axioms Coverage.Direct.least_door
#print axioms Coverage.Direct.low_door
#print axioms Coverage.Direct.low_door_fork
#print axioms Coverage.Direct.low_time
#print axioms Coverage.Direct.low_extrema
#print axioms Coverage.Direct.low_gap_impossible
#print axioms Coverage.Direct.low_gap_law
#print axioms Coverage.Direct.low_least_exit
#print axioms Coverage.Direct.low_leave
#print axioms Coverage.Direct.low_no_lap
#print axioms Coverage.Direct.low_no_repeat
#print axioms Coverage.Direct.low_clock
#print axioms Coverage.Direct.low_count
#print axioms Coverage.Direct.low_order
#print axioms Coverage.Direct.low_split
#print axioms Coverage.Direct.low_sum
#print axioms Coverage.Direct.range_board
#print axioms Coverage.Direct.range_fork
#print axioms Coverage.Direct.range_loop
#print axioms Coverage.Direct.range_order
#print axioms Coverage.Direct.range_return
#print axioms Coverage.Direct.range_stop
#print axioms Coverage.Direct.range_width
#print axioms Coverage.Direct.range_exit
#print axioms Coverage.Direct.range_frequent
#print axioms Coverage.Direct.range_start_point
#print axioms Coverage.RayAttack.ShortWindows.trio_repeat
#print axioms Coverage.GcdAttack.Trio.ring_distance
#print axioms Coverage.GcdAttack.Trio.ring_join_three
#print axioms Coverage.GcdAttack.Trio.ring_join_two
#print axioms Coverage.GcdAttack.Trio.ring_leave
#print axioms Coverage.GcdAttack.Trio.ring_no_fives
#print axioms Coverage.GcdAttack.Trio.ring_no_sevens
#print axioms Coverage.GcdAttack.Trio.ring_pulse
#print axioms Coverage.GcdAttack.Trio.ring_rate_delta
#print axioms Coverage.GcdAttack.Trio.ring_rate_floor
#print axioms Coverage.GcdAttack.Trio.ring_rate_stop
#print axioms Coverage.GcdAttack.Trio.ring_short_blocks
#print axioms Coverage.GcdAttack.Trio.ring_short_corridor
#print axioms Coverage.GcdAttack.Trio.ring_short_mod
#print axioms Coverage.GcdAttack.Trio.ring_short_neighbors
#print axioms Coverage.GcdAttack.Trio.ring_short_repeat
#print axioms Coverage.GcdAttack.Trio.ring_short_route
#print axioms Coverage.GcdAttack.Trio.ring_short_stop
#print axioms Coverage.GcdAttack.Trio.ring_visit
#print axioms Coverage.GcdAttack.Trio.ring_window
#print axioms Coverage.GcdAttack.Trio.ring_window_aux
#print axioms Coverage.GcdAttack.Trio.ring_word_step
#print axioms Coverage.Direct.third_back
#print axioms Coverage.Direct.third_cut
#print axioms Coverage.Direct.third_least
#print axioms Coverage.Direct.third_loop
#print axioms Coverage.Direct.third_residue
#print axioms Coverage.Direct.third_steps
#print axioms Coverage.Direct.third_height
#print axioms Coverage.Direct.third_order
#print axioms Coverage.Direct.third_span
#print axioms Coverage.CoprimeAttack.Fourth.curve_strict
#print axioms Coverage.CoprimeAttack.Fourth.four_data
#print axioms Coverage.CoprimeAttack.Fourth.four_order
#print axioms Coverage.CoprimeAttack.Fourth.four_width
#print axioms Coverage.CoprimeAttack.Fourth.fourth_gap
#print axioms Coverage.CoprimeAttack.Fourth.tight_average
#print axioms Coverage.CoprimeAttack.Fourth.tight_cell
#print axioms Coverage.CoprimeAttack.Fourth.tight_choice
#print axioms Coverage.CoprimeAttack.Fourth.tight_cost
#print axioms Coverage.CoprimeAttack.Fourth.tight_data
#print axioms Coverage.CoprimeAttack.Fourth.tight_escape
#print axioms Coverage.CoprimeAttack.Fourth.tight_extract
#print axioms Coverage.CoprimeAttack.Fourth.tight_first
#print axioms Coverage.CoprimeAttack.Fourth.tight_freeze
#print axioms Coverage.CoprimeAttack.Fourth.tight_huge
#print axioms Coverage.CoprimeAttack.Fourth.tight_lcm
#print axioms Coverage.CoprimeAttack.Fourth.tight_size
#print axioms Coverage.CoprimeAttack.Fourth.tight_slope
#print axioms Coverage.CoprimeAttack.Fourth.tight_small
#print axioms Coverage.CoprimeAttack.Fourth.tight_triple
#print axioms Coverage.CoprimeAttack.Fourth.tight_word
#print axioms Coverage.Direct.four_middle
#print axioms Coverage.Direct.four_strip
#print axioms Coverage.Direct.fourth_least
#print axioms Coverage.Direct.fourth_loop
#print axioms Coverage.Direct.fourth_step
#print axioms Coverage.Direct.least_strip_fan
#print axioms Coverage.Direct.strip_fan
#print axioms Coverage.Direct.strip_fan_drop
#print axioms Coverage.Direct.third_escape
#print axioms Coverage.Direct.trio_block
#print axioms Coverage.Direct.trio_huge
#print axioms Coverage.Direct.trio_stop
#print axioms Coverage.Direct.trio_cell
#print axioms Coverage.Direct.trio_data
#print axioms Coverage.Direct.trio_signal
#print axioms Coverage.Direct.trio_triple
#print axioms Coverage.Direct.trio_zero
#print axioms Coverage.CoprimeAttack.Trio.trio_choice
#print axioms Coverage.CoprimeAttack.Trio.trio_cost
#print axioms Coverage.CoprimeAttack.Trio.trio_first
#print axioms Coverage.CoprimeAttack.Trio.trio_height
#print axioms Coverage.CoprimeAttack.Trio.trio_lcm
#print axioms Coverage.CoprimeAttack.Trio.trio_mean
#print axioms Coverage.CoprimeAttack.Trio.trio_shape
#print axioms Coverage.CoprimeAttack.Trio.trio_sign
#print axioms Coverage.CoprimeAttack.Trio.trio_unit
#print axioms Coverage.GcdAttack.Trio.trio_energy
#print axioms Coverage.GcdAttack.Trio.trio_lower
#print axioms Coverage.GcdAttack.Trio.trio_split
#print axioms Coverage.GcdAttack.Trio.trio_upper
#print axioms Coverage.RayAttack.Large.trio_finite
#print axioms Coverage.RayAttack.Large.trio_params
#print axioms Coverage.Direct.trio_div
#print axioms Coverage.Direct.trio_extract
#print axioms Coverage.Direct.trio_pattern
#print axioms Coverage.Direct.trio_quiet
#print axioms Coverage.Direct.trio_word
