import Coverage.ValeUnit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem vale_separation_of (C : type_of% @vale_choose) (U : type_of% @vale_unit)
    {p q : ℕ} (hp : 3*q < 2*p) (hq : p < 2*q)
    (hl : 0 ≤ Sep.delta p q) (hh : 10^27 < q) :
    320 < (q:ℝ)^5*Sep.delta p q := by
  obtain ⟨n,_,he,hm⟩ := C hh
  have he' : 50*(q:ℝ)*valeL n < 120^n := by exact_mod_cast he
  have hm' : (640:ℝ)*3650*16206^n*valeL n < (q:ℝ)^5 := by exact_mod_cast hm
  have hd := U n hp hq hl
  have hf : (valeL n:ℝ)*(25*q/120^n) < 1/2 := by
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [he']
  have hu : 1/2 < (valeL n:ℝ)*(3650*16206^n*Sep.delta p q) := by
    rw [mul_add] at hd
    linarith only [hd,hf]
  linarith only [hu,mul_le_mul_of_nonneg_right hm'.le hl]

theorem vale_separation {p q : ℕ} (hp : 3*q < 2*p) (hq : p < 2*q)
    (hl : 0 ≤ Sep.delta p q) (hh : 10^27 < q) :
    320 < (q:ℝ)^5*Sep.delta p q :=
  vale_separation_of vale_choose vale_unit hp hq hl hh
end
end Coverage.Direct
