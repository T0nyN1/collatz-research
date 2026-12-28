import Coverage.FlankMove
import Coverage.FlankSplit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_left_of (D : type_of% @flank_far) (M : type_of% @flank_move) (S : type_of% @flank_split)
    {x v g L : ℕ} (p : Meter x v g L) {z t : ℕ}
    (hz : z%4=3) (h : Flank x (3*z-1) z t) : L+4≤t := by
  by_cases h₀ : z=3
  · subst z
    exact False.elim (D p.least h ⟨2,4,by decide⟩)
  let a := 3*(z/4)+2
  have hy : F 2 (3*z-1)=a := by
    change T (T _)=_
    unfold a T
    split_ifs <;> omega
  have hx : F 2 z=3*a+2 := by
    change T (T _)=_
    unfold a T
    split_ifs <;> omega
  obtain ⟨ht,hk⟩ := M h hy hx (by unfold a;omega) (by omega)
  have := S p (n:=a) (t:=t-2) (Or.symm hk)
  omega

theorem flank_left {x v g L : ℕ} (p : Meter x v g L) {z t : ℕ}
    (hz : z%4=3) (h : Flank x (3*z-1) z t) : L+4≤t :=
  flank_left_of flank_far flank_move flank_split p hz h

end
end Coverage.Direct
