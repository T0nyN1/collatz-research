import Coverage.Limit

namespace Coverage
open Collatz InverseBudget Finset

def Through (m s x : ℕ) : Prop := ∀ i ≤ s, m ≤ orbit T i x

/-- Minimum of all forward gains, multiplied by 2^s. Include time zero. -/
def low : ℕ → ℕ → ℕ
  | 0,_ => 1
  | s+1,x => min (2^(s+1)) (3^(x%2)*low s (T x))

theorem low_le {i s : ℕ} (x : ℕ) (h : i ≤ s) :
    low s x * 2^i ≤ 2^s * 3^odds i x := by
  induction i generalizing s x with
  | zero =>
    simp only [odds,pow_zero,mul_one]
    cases s with
    | zero => rfl
    | succ s => exact min_le_left _ _
  | succ i ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [low,pow_succ (2:ℕ) i,pow_succ (2:ℕ) s,odds_first,pow_add]
      apply le_trans (Nat.mul_le_mul_right _ (min_le_right _ _))
      calc
        _ = (low s (T x) * 2^i) * (3^(x%2)*2) := by ring
        _ ≤ (2^s*3^odds i (T x)) * (3^(x%2)*2) :=
          Nat.mul_le_mul_right _ (ih (T x) (by omega))
        _ = _ := by ring

theorem low_attained (s x : ℕ) :
    ∃ i ≤ s, low s x * 2^i = 2^s * 3^odds i x := by
  induction s generalizing x with
  | zero => exact ⟨0,le_rfl,by simp [low,odds]⟩
  | succ s ih =>
    rw [low]
    rcases le_total (2^(s+1)) (3^(x%2)*low s (T x)) with h|h
    · exact ⟨0,by omega,by simp [min_eq_left h,odds]⟩
    obtain ⟨i,hi,he⟩ := ih (T x)
    refine ⟨i+1,by omega,?_⟩
    rw [min_eq_right h,pow_succ,pow_succ (2:ℕ) s,odds_first,pow_add]
    calc
      _ = (low s (T x)*2^i)*(3^(x%2)*2) := by ring
      _ = _ := by rw [he]; ring

theorem low_shift (s x q : ℕ) : low s (x+2^s*q) = low s x := by
  have aux (a b : ℕ) (h : ∀ i ≤ s, odds i a = odds i b) : low s a ≤ low s b := by
    obtain ⟨i,hi,he⟩ := low_attained s b
    have hl := low_le a hi
    rw [h i hi,← he] at hl
    exact Nat.le_of_mul_le_mul_right hl (by positivity)
  have hp (i : ℕ) (hi : i ≤ s) : odds i (x+2^s*q) = odds i x := by
    have he : 2^s*q = 2^i * (2^(s-i)*q) := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hi]
    rw [he]; exact (shift i _ _).2.1
  exact le_antisymm (aux _ _ hp) (aux _ _ fun i hi => (hp i hi).symm)

theorem low_mod (s x : ℕ) : low s x = low s (x % 2^s) := by
  have h := low_shift s (x%2^s) (x/2^s)
  rwa [Nat.mod_add_div] at h

theorem small_step {m i z : ℕ} (hz : m ≤ z) :
    (3*m-(i+1)) * (2*T z) ≤ (3*m-i) * (3^(z%2)*z) := by
  rcases Nat.mod_two_eq_zero_or_one z with h | h
  · rw [show 2*T z=z by unfold T;split <;> omega,h,pow_zero,one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [show 2*T z=3*z+1 by unfold T;split <;> omega,h,pow_one]
    by_cases hi : 3*m ≤ i
    · rw [Nat.sub_eq_zero_of_le (by omega : 3*m ≤ i+1),zero_mul]; omega
    rw [show 3*m-i = (3*m-(i+1)) + 1 by omega,add_mul,mul_add]
    simp; omega

theorem stay {m s x i : ℕ} (h : Through m s x) (hi : i ≤ s) (hm : 0 < m) :
    (3*m-i)*2^i ≤ 3*3^odds i x*x := by
  have he : (3*m-i)*2^i * orbit T i x ≤ 3*m*3^odds i x*x := by
    induction i with
    | zero => simp [odds]
    | succ i ih =>
      have hi' : i ≤ s := by omega
      have hl := small_step (i:=i) (h i hi')
      rw [odds,pow_add,pow_succ,orbit_succ']
      calc
        _ = 2^i * ((3*m-(i+1))*(2*T (orbit T i x))) := by ring
        _ ≤ 2^i * ((3*m-i)*(3^(orbit T i x%2)*orbit T i x)) := Nat.mul_le_mul_left _ hl
        _ = ((3*m-i)*2^i*orbit T i x)*3^(orbit T i x%2) := by ring
        _ ≤ (3*m*3^odds i x*x)*3^(orbit T i x%2) := Nat.mul_le_mul_right _ (ih hi')
        _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (h i hi)).trans (he.trans_eq
      (show 3*m*3^odds i x*x=3*3^odds i x*x*m by ring))) hm

theorem stay_low_of (H : type_of% @stay) :
    ∀ {s x : ℕ}, Through (2^s) s x →
      (3*2^s-s)*2^s ≤ 3*low s (x % 2^s)*x := by
  intro s x h
  obtain ⟨i,hi,he⟩ := low_attained s x
  rw [← low_mod]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^i)
  calc
    _ = ((3*2^s-s)*2^i)*2^s := by ring
    _ ≤ (3*3^odds i x*x)*2^s := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ (by omega : 3*2^s-s ≤ 3*2^s-i)).trans (H h hi (by positivity)))
    _ = 3*(2^s*3^odds i x)*x := by ring
    _ = _ := by rw [← he]; ring

theorem stay_low {s x : ℕ} (h : Through (2^s) s x) :
    (3*2^s-s)*2^s ≤ 3*low s (x % 2^s)*x := stay_low_of stay h
end Coverage
