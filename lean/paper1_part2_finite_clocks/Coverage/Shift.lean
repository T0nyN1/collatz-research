import Coverage.Forward
namespace Coverage
open Collatz InverseBudget Finset

theorem shift (t x q : ℕ) :
    bits t (x + 2^t*q) = bits t x ∧ odds t (x+2^t*q) = odds t x ∧
    orbit T t (x+2^t*q) = orbit T t x + 3^odds t x*q := by
  induction t generalizing x q with
  | zero => simp [bits,odds]
  | succ t ih =>
    have he : (x + 2^(t+1)*q)%2 = x%2 := by rw [pow_succ',mul_assoc]; omega
    have ht : T (x+2^(t+1)*q) = T x + 2^t*(3^(x%2)*q) := by
      rw [pow_succ',mul_assoc]
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · simp [T,h]; omega
      · rw [h,pow_one,mul_left_comm (2^t)]
        unfold T; split_ifs <;> omega
    obtain ⟨hb,ho,hy⟩ := ih (T x) (3^(x%2)*q)
    simp only [bits,odds_first,orbit_succ,he,ht,hb,ho,hy]
    simp [pow_add,mul_assoc]

theorem orbit_join (s t x : ℕ) : orbit T (s+t) x = orbit T t (orbit T s x) := by
  induction t with
  | zero => simp
  | succ t ih => rw [← Nat.add_assoc,orbit_succ',ih,orbit_succ' T t]

theorem odds_join (s t x : ℕ) : odds (s+t) x = odds s x + odds t (orbit T s x) := by
  induction t with
  | zero => simp [odds]
  | succ t ih =>
    rw [← Nat.add_assoc,odds,ih,orbit_join,odds,add_assoc]
end Coverage
