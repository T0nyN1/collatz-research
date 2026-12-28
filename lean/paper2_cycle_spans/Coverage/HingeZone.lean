import Coverage.HingeWest
import Coverage.HingeEast
import Coverage.HingeA
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem hinge_zone_of (S : type_of% @hinge_split) (M : type_of% @hinge_move) (H : type_of% @hinge_h) (Z : type_of% @hinge_z) (A : type_of% @hinge_a) (R : type_of% @hinge_mirror) (W : type_of% @hinge_west) (E : type_of% @hinge_east)
    {x v g L : ℕ} (p : Meter x v g L) : Wing x L 2 17 18 := by
  apply S (m:=18) (f:=17)
  · apply S (m:=36) (f:=17)
    · refine M (i:=3) (y:=1552) (u:=6561) (z:=173) (v:=729) ?_ ?_ ?_ ?_
      · decide
      · decide
      · decide
      apply Z (j:=3) (a:=460) (b:=1944) p <;> decide
    · apply S (m:=72) (f:=53)
      · apply S (m:=144) (f:=53)
        · refine M (i:=5) (y:=10874) (u:=59049) (z:=1210) (v:=6561) ?_ ?_ ?_ ?_
          · decide
          · decide
          · decide
          apply Z (j:=12) (a:=6788) (b:=36864) p <;> decide
        · refine M (i:=5) (y:=13466) (u:=19683) (z:=13472) (v:=19683) ?_ ?_ ?_ ?_
          · decide
          · decide
          · decide
          apply H (j:=13) (a:=16812) (b:=24576) p <;> decide
      · apply S (m:=144) (f:=125)
        · apply S (m:=288) (f:=125)
          · refine M (i:=6) (y:=12818) (u:=59049) (z:=475) (v:=2187) ?_ ?_ ?_ ?_
            · decide
            · decide
            · decide
            apply H (j:=14) (a:=10668) (b:=49152) p <;> decide
          · refine M (i:=6) (y:=127028) (u:=177147) (z:=4706) (v:=6561) ?_ ?_ ?_ ?_
            · decide
            · decide
            · decide
            apply Z (j:=13) (a:=52868) (b:=73728) p <;> decide
        · apply S (m:=288) (f:=269)
          · apply S (m:=576) (f:=269)
            · refine M (i:=7) (y:=124112) (u:=531441) (z:=13796) (v:=59049) ?_ ?_ ?_ ?_
              · decide
              · decide
              · decide
              apply Z (j:=14) (a:=34436) (b:=147456) p <;> decide
            · refine M (i:=7) (y:=129944) (u:=177147) (z:=14440) (v:=19683) ?_ ?_ ?_ ?_
              · decide
              · decide
              · decide
              apply H (j:=15) (a:=72108) (b:=98304) p <;> decide
          · apply S (m:=576) (f:=557)
            · apply S (m:=1152) (f:=557)
              · refine M (i:=8) (y:=128486) (u:=531441) (z:=4760) (v:=19683) ?_ ?_ ?_ ?_
                · decide
                · decide
                · decide
                apply H (j:=16) (a:=47532) (b:=196608) p <;> decide
              · refine M (i:=8) (y:=1182620) (u:=1594323) (z:=4867) (v:=6561) ?_ ?_ ?_ ?_
                · decide
                · decide
                · decide
                apply Z (j:=15) (a:=218756) (b:=294912) p <;> decide
            · exact E p
  · apply S (m:=36) (f:=35)
    · apply S (m:=72) (f:=35)
      · refine M (i:=4) (y:=532) (u:=2187) (z:=533) (v:=2187) ?_ ?_ ?_ ?_
        · decide
        · decide
        · decide
        apply R
        apply A (j:=0) (a:=532) (b:=2187) p <;> decide
      · apply S (m:=144) (f:=107)
        · apply S (m:=288) (f:=107)
          · apply S (m:=576) (f:=107)
            · refine M (i:=7) (y:=1829) (u:=19683) (z:=610) (v:=6561) ?_ ?_ ?_ ?_
              · decide
              · decide
              · decide
              apply Z (j:=0) (a:=610) (b:=6561) p <;> decide
            · refine M (i:=7) (y:=35012) (u:=59049) (z:=11672) (v:=19683) ?_ ?_ ?_ ?_
              · decide
              · decide
              · decide
              apply H (j:=12) (a:=65572) (b:=110592) p <;> decide
          · apply S (m:=576) (f:=395)
            · exact W p
            · apply S (m:=1152) (f:=971)
              · apply S (m:=2304) (f:=971)
                · refine M (i:=9) (y:=37331) (u:=177147) (z:=37334) (v:=177147) ?_ ?_ ?_ ?_
                  · decide
                  · decide
                  · decide
                  apply H (j:=17) (a:=745776) (b:=3538944) p <;> decide
                · refine M (i:=9) (y:=41968) (u:=59049) (z:=41969) (v:=59049) ?_ ?_ ?_ ?_
                  · decide
                  · decide
                  · decide
                  apply R
                  apply A (j:=0) (a:=41968) (b:=59049) p <;> decide
              · refine M (i:=8) (y:=163235) (u:=177147) (z:=163241) (v:=177147) ?_ ?_ ?_ ?_
                · decide
                · decide
                · decide
                apply H (j:=13) (a:=203812) (b:=221184) p <;> decide
        · apply S (m:=288) (f:=251)
          · refine M (i:=6) (y:=8579) (u:=19683) (z:=8581) (v:=19683) ?_ ?_ ?_ ?_
            · decide
            · decide
            · decide
            apply H (j:=11) (a:=24100) (b:=55296) p <;> decide
          · apply S (m:=576) (f:=539)
            · apply S (m:=1152) (f:=539)
              · refine M (i:=8) (y:=1535) (u:=6561) (z:=13817) (v:=59049) ?_ ?_ ?_ ?_
                · decide
                · decide
                · decide
                apply R
                apply H (j:=0) (a:=1535) (b:=6561) p <;> decide
              · refine M (i:=8) (y:=14447) (u:=19683) (z:=130025) (v:=177147) ?_ ?_ ?_ ?_
                · decide
                · decide
                · decide
                apply R
                apply H (j:=0) (a:=14447) (b:=19683) p <;> decide
            · apply S (m:=1152) (f:=1115)
              · apply S (m:=2304) (f:=1115)
                · refine M (i:=9) (y:=4763) (u:=19683) (z:=42869) (v:=177147) ?_ ?_ ?_ ?_
                  · decide
                  · decide
                  · decide
                  apply R
                  apply H (j:=0) (a:=4763) (b:=19683) p <;> decide
                · refine M (i:=9) (y:=43814) (u:=59049) (z:=394328) (v:=531441) ?_ ?_ ?_ ?_
                  · decide
                  · decide
                  · decide
                  apply R
                  apply H (j:=0) (a:=43814) (b:=59049) p <;> decide
              · refine M (i:=8) (y:=58103) (u:=59049) (z:=522935) (v:=531441) ?_ ?_ ?_ ?_
                · decide
                · decide
                · decide
                apply H (j:=9) (a:=367268) (b:=373248) p <;> decide
    · refine M (i:=3) (y:=6473) (u:=6561) (z:=6479) (v:=6561) ?_ ?_ ?_ ?_
      · decide
      · decide
      · decide
      apply Z (j:=10) (a:=9092) (b:=9216) p <;> decide

theorem hinge_zone {x v g L : ℕ} (p : Meter x v g L) : Wing x L 2 17 18 :=
  hinge_zone_of hinge_split hinge_move hinge_h hinge_z hinge_a hinge_mirror hinge_west hinge_east p

end
end Coverage.Direct
