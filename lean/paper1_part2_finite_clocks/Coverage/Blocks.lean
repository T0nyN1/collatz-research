import Coverage.Denom
namespace Coverage.Sep
open Nat

theorem next_stage (D : type_of% @denom) {n : ℕ} (hl : lcmUpto (5*n+1) ≤ 432^n) :
    lcmUpto (5*(6*n+1)+1) ≤ 432^(6*n+1) := by
  rw [show 5*(6*n+1)+1 = 6*(5*n+1) by omega]
  apply (D _).trans
  exact (Nat.mul_le_mul_left _ hl).trans (le_of_eq (by rw [← pow_add];congr 1;omega))

theorem pick (D : type_of% @denom) {v : ℕ} (hv : 2580 ≤ v) :
    ∃ n : ℕ, Odd n ∧ 43 ≤ n ∧ 60*n ≤ v ∧ v < 60*(6*n+1) ∧ lcmUpto (5*n+1) ≤ 432^n := by
  induction v, hv using Nat.le_induction with
  | base =>
    have h : lcmUpto (5*0+1) ≤ 432^0 := by simp [lcmUpto,Finset.Icc_self]
    exact ⟨43,⟨21,rfl⟩,le_rfl,le_rfl,by decide,
      next_stage (n:=7) D (next_stage (n:=1) D (next_stage (n:=0) D h))⟩
  | succ v _ ih =>
    obtain ⟨n,hn,hb,hlo,hhi,hl⟩ := ih
    by_cases h : v+1 < 60*(6*n+1)
    · exact ⟨n,hn,hb,by omega,h,hl⟩
    exact ⟨6*n+1,⟨3*n,by omega⟩,by omega,by omega,by omega,next_stage D hl⟩

theorem growth {n : ℕ} (hn : 43 ≤ n) : 840*n*3^n < 4^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [pow_succ,pow_succ]
    have h := Nat.mul_le_mul_right (3^n) (show 840*(n+1)*3 ≤ 4*(840*n) by omega)
    linarith only [h,ih]

theorem block_est (D : type_of% @denom) {v : ℕ} (hv : 2580 ≤ v) :
    ∃ n : ℕ, Odd n ∧
      (lcmUpto (5*n):ℝ)*(v*(1/576)^n + 5529600^n*(2/3)^v) < 1 := by
  obtain ⟨n,hn,hb,hlo,hhi,hl⟩ := pick D hv
  have hL : (lcmUpto (5*n):ℝ) ≤ 432^n := by
    exact_mod_cast (Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto
      (show 5*n ≤ 5*n+1 by omega))).trans hl
  have hg : 2*(v:ℝ)*3^n < 4^n := by
    exact_mod_cast Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (3^n)
      (show 2*v ≤ 840*n by omega)) (growth hb)
  have h1 : (432:ℝ)^n*(v*(1/576)^n) < 1/2 := by
    rw [mul_left_comm,← mul_pow,show (432:ℝ)*(1/576)=3/4 by norm_num,div_pow]
    field_simp
    linarith only [hg]
  have h2 : (432:ℝ)^n*(5529600^n*(2/3)^v) ≤ 1/2 := by
    calc
      _ ≤ (432:ℝ)^n*(5529600^n*(2/3)^(60*n)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) hlo)
            (by positivity)) (by positivity)
      _ = (432*5529600*(2/3)^60:ℝ)^n := by rw [pow_mul,mul_pow,mul_pow 432];ring
      _ ≤ (1/2:ℝ)^n := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ ≤ (1/2:ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := pow_one _
  refine ⟨n,hn,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hL (by positivity)) ?_⟩
  rw [mul_add]
  linarith only [h1,h2]
end Coverage.Sep
