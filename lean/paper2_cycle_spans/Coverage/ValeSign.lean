import Coverage.ValeShape
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem vale_sign_of (S : type_of% @vale_shape) (n : ℕ) {z : ℝ} (hz : 1 < z) (he : z < 3/2) :
    |valeForm n z/z| ≤ 49/120^n ∧
    (z < 4/3 → valeForm n z/z < 0) ∧
    (4/3 < z → 0 < valeForm n z/z) := by
  obtain ⟨hg,hl,hu,h1,h2⟩ := S hz he
  have h0 : 0 < z := by linarith
  have hk : |valeC n z| ≤ 49 := by
    rw [abs_le,valeC,valeK]
    split <;> push_cast <;> constructor <;> linarith
  unfold valeForm
  refine ⟨?_,?_,?_⟩
  · rw [abs_div,abs_of_pos h0,abs_mul,abs_pow]
    calc
      _ ≤ |valeG z|^n*|valeC n z| := div_le_self (by positivity) hz.le
      _ ≤ (1/120)^n*49 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hg n)
        hk (abs_nonneg _) (by positivity)
      _ = _ := by rw [div_pow,one_pow];ring
  · intro h
    obtain ⟨h3,h4⟩ := h1 h
    apply div_neg_of_neg_of_pos _ h0
    apply mul_neg_of_pos_of_neg (pow_pos h3 n)
    rw [valeC,valeK]
    split <;> push_cast <;> linarith
  intro h
  obtain ⟨h3,h4⟩ := h2 h
  apply div_pos _ h0
  by_cases hn : n%2=0
  · have hp := (Nat.even_iff.mpr hn).pow_pos h3.ne
    apply mul_pos hp
    rw [valeC,valeK,ite_eq_left hn]
    push_cast;linarith
  have ho := Nat.not_even_iff_odd.mp (fun h => hn (Nat.even_iff.mp h))
  apply mul_pos_of_neg_of_neg (ho.pow_neg h3)
  rw [valeC,valeK,ite_eq_right hn]
  push_cast;linarith

theorem vale_sign (n : ℕ) {z : ℝ} (hz : 1 < z) (he : z < 3/2) :
    |valeForm n z/z| ≤ 49/120^n ∧
    (z < 4/3 → valeForm n z/z < 0) ∧
    (4/3 < z → 0 < valeForm n z/z) :=
  vale_sign_of vale_shape n hz he
end
end Coverage.Direct
