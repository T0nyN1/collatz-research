import Coverage.FlankBack
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_loan_of (B : type_of% @flank_back) (R : type_of% @meter_ratio_price)
    {x v g L : ℕ} (p : Meter x v g L) {z t : ℕ}
    (hm : z%3=2) (h : Flank x (3*z-1) z t) :
    L≤1+t ∧ (L=1+t → ∃ r, FirstEven (3*(2*z/3)) r ∧ F r (3*(2*z/3))%4=2) := by
  have he : F 1 (2*z/3)=z := by change T _=_;unfold T;split <;> omega
  have ha : F 1 (3*(2*z/3))=3*z-1 := by change T _=_;unfold T;split <;> omega
  have q := R p (b:=2*z/3) (j:=1+t) (B h ha he)
  exact ⟨q.1,fun e => (q.2 e).2⟩

theorem flank_loan {x v g L : ℕ} (p : Meter x v g L) {z t : ℕ}
    (hm : z%3=2) (h : Flank x (3*z-1) z t) :
    L≤1+t ∧ (L=1+t → ∃ r, FirstEven (3*(2*z/3)) r ∧ F r (3*(2*z/3))%4=2) :=
  flank_loan_of flank_back meter_ratio_price p hm h

end
end Coverage.Direct
