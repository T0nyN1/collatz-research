import Coverage.TrioUnit
namespace Coverage.CoprimeAttack.Trio
open Coverage.Direct

set_option exponentiation.threshold 1000 in
theorem trio_scale {n t : ℕ} (ht : t = 661*n/50+8) :
    1168*(125*16206)^n < 3^t := by
  apply lt_of_pow_lt_pow_left₀ 50 (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul]
  calc
    _ < 3^(7*50)*(3^661)^n := by
      have h : 1168^50 < 3^(7*50) := by decide
      have he := Nat.pow_le_pow_left (show (125*16206)^50 ≤ 3^661 by decide +kernel) n
      rw [mul_comm n 50,pow_mul (125*16206) 50 n]
      exact (Nat.mul_lt_mul_of_pos_right h (by positivity)).trans_le (Nat.mul_le_mul_left _ he)
    _ ≤ _ := by
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem trio_height_of (U : type_of% @trio_unit)
    {p q n t : ℕ} {X : ℝ} (hp : 3*q < 2*p) (hq : p < 2*q) (hl : 0 < Sep.delta p q)
    (hx : 3*Sep.delta p q*X ≤ 4*q) (hu : 50*q*valeL n < 125^n) (ht : t = 661*n/50+8) :
    6*X < (3:ℝ)^t := by
  have hu' : 50*(q:ℝ)*valeL n < 125^n := by exact_mod_cast hu
  have hd := U n hp hq hl.le
  have hf : (valeL n:ℝ)*(25*q/125^n) < 1/2 := by
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hu']
  have hg : 1/2 < (valeL n:ℝ)*(3650*16206^n*Sep.delta p q) := by
    rw [mul_add] at hd
    linarith only [hd,hf]
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  calc
    _ < (16:ℝ)*q*valeL n*3650*16206^n := by
      apply lt_of_mul_lt_mul_left _ hl.le
      linarith only [hx,mul_lt_mul_of_pos_left hg hq']
    _ < 1168*(125*16206)^n := by
      rw [mul_pow]
      linarith only [mul_lt_mul_of_pos_right hu' (by positivity : 0 < (16206:ℝ)^n)]
    _ < _ := by exact_mod_cast trio_scale ht

theorem trio_height {p q n t : ℕ} {X : ℝ} (hp : 3*q < 2*p) (hq : p < 2*q)
    (hl : 0 < Sep.delta p q) (hx : 3*Sep.delta p q*X ≤ 4*q)
    (hu : 50*q*valeL n < 125^n) (ht : t = 661*n/50+8) : 6*X < (3:ℝ)^t :=
  trio_height_of trio_unit hp hq hl hx hu ht

end Coverage.CoprimeAttack.Trio
