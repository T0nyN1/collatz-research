import Coverage.MeterHalf
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_free_of (S : type_of% @meter_half)
    {x v g L : ℕ} (p : Meter x v g L) {z r e i j : ℕ}
    (hz : z%2=1) (h : RollHit x z) (hr : TurnEven (z/2) r e)
    (he : F j (z/2)=F i g) (hi : i≤L ∨ 2<F i g) :
    i+(r+2)≤j := by
  have hh : i≤L := by
    rcases hi with hl|hl
    · exact hl
    by_contra! hg
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hg.le
    rw [hk,addF,p.hit] at hl
    have := Coverage.one_small k
    change F k 1=1 ∨ F k 1=2 at this
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
  have hf := p.hit
  rw [hk,addF,←he] at hf
  have := S p hz h hr (show F (j+k) (z/2)=1 by rw [addF];exact hf)
  omega

theorem meter_free {x v g L : ℕ} (p : Meter x v g L) {z r e i j : ℕ}
    (hz : z%2=1) (h : RollHit x z) (hr : TurnEven (z/2) r e)
    (he : F j (z/2)=F i g) (hi : i≤L ∨ 2<F i g) :
    i+(r+2)≤j :=
  meter_free_of meter_half p hz h hr he hi

end
end Coverage.Direct
