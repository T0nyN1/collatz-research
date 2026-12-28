import Coverage.SidAll
import Coverage.ArcCorner
import Coverage.ArcError
import Coverage.ArcPairs
-- T289 (audit copy): import block pruned; removed: 
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
structure SidCell (p q : ℕ) (f g : ℕ → ℤ) : Prop where
  rule : ArcRule p q f g
  bit : ∀ r < q, 1 ≤ g r ∧ g r ≤ 2 ∧ f r%2 = 2-g r ∧ (g r=2 → f r%4=2)
  step : ∀ r < q, p ≤ q+r → g r ≤ g (arcJump p q r)

theorem sid_col_base {p q k i r : ℕ} {y a : ℕ → ℤ}
    (d : SidData p q k y a) (hk : k ≤ q) (hi : i < k) (hr : r < i) :
    arcShift q i a r = 2 := by
  have ht := arc_at_lt (show i ≤ q by omega) (show r < q by omega)
  have ha := d.high _ ht (by unfold arcAt; split <;> omega)
  rw [arcShift,arcSc,ite_eq_right hr.not_ge,ha,mul_one]

theorem sid_col_same {p q k i : ℕ} {y a : ℕ → ℤ}
    (d : SidData p q k y a) : arcShift q i a i = 1 := by
  simp [arcShift,arcSc,arcAt,d.base]

theorem sid_column_of (S : type_of% @arc_shift)
    {p q k j : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q)
    (d : SidData p q k y a) (hk : k ≤ q) (hj : j < k) :
    SidCell p q (arcShift q j y) (arcShift q j a) := by
  have h := S b (hj.le.trans hk) d.rule
  have hl (r : ℕ) (hr : r < q) : 1 ≤ arcShift q j a r ∧ arcShift q j a r ≤ 2 ∧
      arcShift q j y r%2 = 2-arcShift q j a r ∧
      (arcShift q j a r=2 → arcShift q j y r%4=2) := by
    have ht := arc_at_lt (hj.le.trans hk) hr
    obtain ⟨h₁,h₂⟩ := d.low _ ht
    have h₃ := d.parity _ ht
    by_cases h' : j ≤ r
    · simpa only [arcShift,arcSc,ite_eq_left h',one_mul] using And.intro h₁ (And.intro h₂ h₃)
    rw [sid_col_base d hk hj (by omega)]
    simp only [arcShift,arcSc,ite_eq_right h']
    rw [d.high _ ht (by unfold arcAt;split <;>omega)] at h₃
    omega
  refine ⟨h,hl,?_⟩
  intro r hr hd
  have h₁ := hl r hr
  have h₂ := hl _ (arc_lt b hr)
  have h₃ := h r hr
  rw [arcFac,ite_eq_left hd] at h₃
  by_cases ht : arcShift q j a r = 2
  · have he := h₁.2.2.2 ht
    omega
  omega

theorem sid_column {p q k j : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q)
    (d : SidData p q k y a) (hk : k ≤ q) (hj : j < k) :
    SidCell p q (arcShift q j y) (arcShift q j a) :=
  sid_column_of arc_shift b d hk hj
end
end Coverage.Direct
