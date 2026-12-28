import Coverage.FlankOdd
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_three_of (M : type_of% @flank_move) (O : type_of% @flank_odd)
    {x v g L : ℕ} (p : Meter x v g L) {b t : ℕ}
    (hb : b%8=3) (h : Flank x (9*b+2) b t ∨ Flank x (3*b) b t) : L+3≤t := by
  let z := 9*(b/8)+4
  have hz : 4≤z ∧ z%3=1 := by unfold z;omega
  have he : F 3 b=z := by
    change T (T (T _))=_;unfold T z;split_ifs <;> omega
  have hh : F 3 (9*b+2)=3*z-1 := by
    change T (T (T _))=_;unfold T z;split_ifs <;> omega
  have hh' : F 3 (3*b)=3*z-1 := by
    change T (T (T _))=_;unfold T z;split_ifs <;> omega
  have ha : 3≤t ∧ Flank x (3*z-1) z (t-3) := by
    rcases h with h|h
    · exact M h hh he (by omega) (by omega)
    exact M h hh' he (by omega) (by omega)
  have := O p (Or.inr hz.2) ha.2
  omega

theorem flank_three {x v g L : ℕ} (p : Meter x v g L) {b t : ℕ}
    (hb : b%8=3) (h : Flank x (9*b+2) b t ∨ Flank x (3*b) b t) : L+3≤t :=
  flank_three_of flank_move flank_odd p hb h

end
end Coverage.Direct
