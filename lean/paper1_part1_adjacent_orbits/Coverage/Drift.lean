import Coverage.Tree
namespace Coverage

/-- If r odd letters by step j would force success, pay a negative
    exponential moment of the odd count. Only r units of fuel are needed. -/
theorem fail_estimate {B g : ℚ} (hb : 0 ≤ B) {j n r : ℕ} (hn : r ≤ n)
    (h : B * 2^j < 3^r * g) :
    1 - prob B j n g ≤ (3/4)^j * (3/2)^r := by
  induction j generalizing n r g with
  | zero =>
    rw [pow_zero, one_mul]
    have hl : (1:ℚ) ≤ (3/2)^r := one_le_pow₀ (by norm_num)
    linarith [(prob_unit B 0 n g).1]
  | succ j ih =>
    by_cases hg : B < g
    · rw [prob_hit hg, sub_self]; positivity
    cases r with
    | zero =>
      rw [pow_zero,one_mul] at h
      have hh : (1:ℚ) ≤ 2^(j+1) := one_le_pow₀ (by norm_num)
      exact (hg ((le_mul_of_one_le_right hb hh).trans_lt h)).elim
    | succ r =>
      cases n with
      | zero => omega
      | succ n =>
        rw [pow_succ,pow_succ] at h
        have he := ih (g:=g/2) hn (by rw [pow_succ]; linarith)
        have hf := ih (g:=3*g/2) (Nat.le_of_succ_le_succ hn) (by linarith)
        rw [prob,ite_eq_right hg, pow_succ,pow_succ]
        rw [pow_succ (3/2:ℚ) r] at he
        linarith

theorem drift {k : ℕ} (hk : 0 < k) :
    (1/4:ℚ) ≤ prob ((2:ℚ)^k) (18*k) (12*k) 1 := by
  have hs : (2:ℚ)^k * 2^(18*k) < 3^(12*k) * 1 := by
    rw [mul_one, ← pow_add, show k+18*k=19*k by omega,pow_mul,pow_mul]
    exact pow_lt_pow_left₀ (by norm_num) (by positivity) hk.ne'
  have hf := fail_estimate (by positivity) (le_refl (12*k)) hs
  rw [pow_mul,pow_mul,← mul_pow] at hf
  have hx : ((3/4:ℚ)^18 * (3/2)^12)^k ≤ 3/4 := by
    calc
      _ ≤ ((3/4:ℚ)^18 * (3/2)^12)^1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hk
      _ ≤ _ := by norm_num
  linarith
end Coverage
