import Coverage.ValeMean
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.Sep Real

theorem vale_unit_of (M : type_of% @vale_mean)
    (n : ℕ) {p q : ℕ} (hp : 3*q < 2*p) (hq : p < 2*q)
    (hl : 0 ≤ Sep.delta p q) :
    1 ≤ (valeL n:ℝ)*(3650*16206^n*Sep.delta p q + 25*q/120^n) := by
  obtain ⟨F,D,hD,hb,hc,h1,h2,h3,h4⟩ := M n
  let A := 2*(p:ℝ)-3*q
  let B := 2*(q:ℝ)-p
  let W := A*(F 1-F (4/3))+B*(F (3/2)-F (4/3))
  have ha : 0 < A := sub_pos.mpr (by exact_mod_cast hp)
  have he : 0 < B := sub_pos.mpr (by exact_mod_cast hq)
  have h0 : 0 < W := add_pos (mul_pos ha h1) (mul_pos he h3)
  have hw : W ≤ 25*q/120^n := by
    have hab : A+B ≤ q := by
      unfold A B
      linarith only [show (p:ℝ) < 2*q by exact_mod_cast hq]
    calc
      _ ≤ A*(25/120^n)+B*(25/120^n) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 ha.le) (mul_le_mul_of_nonneg_left h4 he.le)
      _ = (A+B)*(25/120^n) := by ring
      _ ≤ q*(25/120^n) := mul_le_mul_of_nonneg_right hab (by positivity)
      _ = _ := by ring
  have hi : Cleared (valeL n) (D*Sep.delta p q+W) := by
    have ht := hc 1 (Or.inl rfl)
    have hu := hc (4/3) (Or.inr (Or.inl rfl))
    have hv := hc (3/2) (Or.inr (Or.inr rfl))
    have hh := ((ht.sub hu).smul (2*(p:ℤ)-3*q)).add ((hv.sub hu).smul (2*(q:ℤ)-p))
    push_cast at hh
    have hl4 : log 4=2*log 2 := by
      rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)];ring
    rw [log_one,log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),hl4] at hh
    convert hh using 1
    unfold W A B Sep.delta
    ring
  have hpos := add_pos_of_nonneg_of_pos (mul_nonneg hD hl) h0
  exact (large_of_cleared (Nat.lcmUpto_pos _) hi hpos).trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hb hl) hw)
      (by positivity))

theorem vale_unit (n : ℕ) {p q : ℕ} (hp : 3*q < 2*p) (hq : p < 2*q)
    (hl : 0 ≤ Sep.delta p q) :
    1 ≤ (valeL n:ℝ)*(3650*16206^n*Sep.delta p q + 25*q/120^n) :=
  vale_unit_of vale_mean n hp hq hl
end
end Coverage.Direct
