import Coverage.FlankLeft
import Coverage.FlankDown
import Coverage.FlankRight
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_odd_of (D : type_of% @flank_far) (M : type_of% @flank_move) (A : type_of% @flank_down) (B : type_of% @flank_left) (C : type_of% @flank_right)
    {x v g L : ℕ} (p : Meter x v g L) {z t : ℕ}
    (hz : z%2=1 ∨ z%3=1) (h : Flank x (3*z-1) z t) : L≤t := by
  induction z using Nat.strong_induction_on generalizing t with
  | ind z ih =>
    by_cases he : z%2=0
    · exact C p he (by omega) h
    by_cases hr : z%4=3
    · have := B p hr h;omega
    by_cases hs : z=1
    · subst z;exact False.elim (D p.least h ⟨1,0,by decide⟩)
    let n := z/4
    have hn : 0<n := by unfold n;omega
    have hh : z=4*n+1 := by unfold n;omega
    have hd : 3*n+1<z := by omega
    rw [hh] at h
    obtain ⟨ha,hb⟩ := A n
    obtain ⟨ht,hk⟩ := M h ha hb (by omega) (by omega)
    have := ih _ hd (Or.inr (by omega)) hk
    omega

theorem flank_odd {x v g L : ℕ} (p : Meter x v g L) {z t : ℕ}
    (hz : z%2=1 ∨ z%3=1) (h : Flank x (3*z-1) z t) : L≤t :=
  flank_odd_of flank_far flank_move flank_down flank_left flank_right p hz h

end
end Coverage.Direct
