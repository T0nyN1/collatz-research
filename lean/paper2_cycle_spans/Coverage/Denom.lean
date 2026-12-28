import Mathlib.Tactic
import Mathlib.NumberTheory.Chebyshev
namespace Coverage.Sep
open Nat Finset

def multi (m : ℕ) : ℕ := (3*m+3*m).choose (3*m) * (2*m+m).choose m

theorem carry {m q : ℕ} (lo : m < q) (hi : q ≤ 6*m) :
    q ≤ 3*m%q + 3*m%q ∨ q ≤ m%q + 2*m%q := by
  rw [Nat.mod_eq_of_lt lo]
  by_cases h1 : 3*m < q
  · rw [Nat.mod_eq_of_lt h1];omega
  by_cases h2 : 2*m < q
  · rw [Nat.mod_eq_of_lt h2];omega
  by_cases h3 : 2*q ≤ 3*m
  · right
    rw [Nat.mod_eq_sub_mod (show 2*m ≥ q by omega),
      Nat.mod_eq_of_lt (show 2*m-q < q by omega)]
    omega
  left
  rw [Nat.mod_eq_sub_mod (show 3*m ≥ q by omega),
    Nat.mod_eq_of_lt (show 3*m-q < q by omega)]
  omega

theorem choose_cost {n k : ℕ} (hk : k ≤ n) (a b : ℕ) :
    a^k * b^(n-k) * n.choose k ≤ (a+b)^n := by
  rw [add_pow]
  simpa only [Nat.cast_id] using (single_le_sum (f:=fun i => a^i * b^(n-i) * n.choose i)
    (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem multi_bound (m : ℕ) : multi m ≤ 432^m := by
  have ha : (3*m+3*m).choose (3*m) ≤ 64^m := by
    have h := choose_cost (n:=3*m+3*m) (k:=3*m) (by omega) 1 1
    rw [show 3*m+3*m=6*m by omega,pow_mul (1+1)] at h
    rw [show 3*m+3*m=6*m by omega];simpa using h
  have hb : 4^m * (2*m+m).choose m ≤ 27^m := by
    have h := choose_cost (n:=2*m+m) (k:=m) (by omega) 1 2
    rw [Nat.add_sub_cancel,pow_mul 2,one_pow,one_mul] at h
    rw [show 2*m+m=3*m by omega,pow_mul (1+2)] at h
    rw [show 2*m+m=3*m by omega];exact h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4^m)
  rw [multi,←mul_pow (4:ℕ) 432]
  calc
    _ = (3*m+3*m).choose (3*m) * (4^m * (2*m+m).choose m) := by ring
    _ ≤ 64^m * 27^m := Nat.mul_le_mul ha hb
    _ = _ := by rw [←mul_pow];rfl

theorem denom_dvd (m : ℕ) :
    lcmUpto (6*m) ∣ multi m * lcmUpto m := by
  by_cases hm : m=0
  · subst m; simp [multi,lcmUpto]
  let A := (3*m+3*m).choose (3*m)
  let B := (2*m+m).choose m
  have ha : A ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hb : B ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hM : multi m ≠ 0 := mul_ne_zero ha hb
  apply (Nat.factorization_prime_le_iff_dvd (lcmUpto_ne_zero _)
    (mul_ne_zero hM (lcmUpto_ne_zero _))).mp
  intro p hp
  rw [factorization_mul hM (lcmUpto_ne_zero m),show multi m=A*B by rfl,
    factorization_mul ha hb,Finsupp.add_apply,Finsupp.add_apply,
    factorization_lcmUpto _ hp,factorization_lcmUpto _ hp]
  let b := log p (6*m)+1
  have hA : log p (3*m+3*m) < b := by unfold b;rw [show 3*m+3*m=6*m by omega];omega
  have hB : log p (2*m+m) < b := Nat.lt_succ_of_le (log_mono_right (by omega))
  unfold A B
  rw [factorization_choose' hp hA,factorization_choose' hp hB]
  let U := (Ico 1 b).filter (fun i => p^i ≤ 3*m%p^i+3*m%p^i)
  let V := (Ico 1 b).filter (fun i => p^i ≤ m%p^i+2*m%p^i)
  have hs : Ico (log p m + 1) b ⊆ U ∪ V := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hl' := (lt_pow_succ_log_self hp.one_lt m).trans_le (Nat.pow_le_pow_right hp.pos hl)
    have hu' : p^i ≤ 6*m := (Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ hu)).trans
      (Nat.pow_log_le_self _ (by omega))
    have hg : i ∈ Ico 1 b := mem_Ico.mpr ⟨by omega,hu⟩
    rcases carry hl' hu' with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hg,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hg,h⟩)
  have hc := (card_le_card hs).trans (card_union_le U V)
  rw [Nat.card_Ico] at hc
  change log p (6*m) ≤ U.card+V.card+log p m
  unfold b at hc
  omega

theorem denom (m : ℕ) : lcmUpto (6*m) ≤ 432^m * lcmUpto m := by
  have hm : 0 < multi m := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  exact (Nat.le_of_dvd (Nat.mul_pos hm (lcmUpto_pos _)) (denom_dvd m)).trans
    (Nat.mul_le_mul_right _ (multi_bound _))

end Coverage.Sep
