import Coverage.BorderDuo
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem border_even_of (D : type_of% @flank_far) (M : type_of% @flank_move) (O : type_of% @flank_odd) (B : type_of% @flank_loan)
    {x v g L : ℕ} (p : Meter x v g L) {z t : ℕ}
    (hz : z%2=0) (hm : z%3≠0) (h : Flank x (3*z-2) z t) : L≤t := by
  have hp : 6≤z := by
    by_contra! hc
    apply D p.least h
    rcases show z=2 ∨ z=4 by omega with rfl|rfl
    · exact ⟨1,0,by decide⟩
    exact ⟨3,0,by decide⟩
  have hh : F 1 (3*z-2)=3*(z/2)-1 := by change T _=_;unfold T;split <;> omega
  have hl : F 1 z=z/2 := by change T _=_;unfold T;split <;> omega
  obtain ⟨ht,hk⟩ := M h hh hl (by omega) (by omega)
  by_cases hc : z/2%3=1
  · have := O p (Or.inr hc) hk;omega
  have := (B p (by omega) hk).1
  omega

theorem border_even {x v g L : ℕ} (p : Meter x v g L) {z t : ℕ}
    (hz : z%2=0) (hm : z%3≠0) (h : Flank x (3*z-2) z t) : L≤t :=
  border_even_of flank_far flank_move flank_odd flank_loan p hz hm h

end
end Coverage.Direct
