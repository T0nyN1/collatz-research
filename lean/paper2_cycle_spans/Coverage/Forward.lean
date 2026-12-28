import Collatz.Basic.Defs
import Coverage.Cylinder
import Coverage.Words
import InverseBudget
-- T289 (audit copy): import block pruned; removed: Coverage.Lift

namespace Coverage
open Collatz InverseBudget Finset

/-- Actual parity word, start at index 0, omit the endpoint. -/
def bits : ℕ → ℕ → Word
  | 0,_ => []
  | t+1,x => (decide (x%2 = 1)) :: bits t (T x)

@[simp] theorem bits_len (t x : ℕ) : (bits t x).length = t := by
  induction t generalizing x <;> simp_all [bits]

@[simp] theorem bits_odd (t x : ℕ) : odd (bits t x) = odds t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [bits,odds_first,odd,ih]
    simp; split <;> omega

theorem expansion (t x : ℕ) :
    2^t * orbit T t x = 3^odds t x * x + num (bits t x) := by
  induction t generalizing x with
  | zero => simp [odds,bits,num]
  | succ t ih =>
    rw [orbit_succ,pow_succ',mul_assoc,ih,bits,odds_first]
    by_cases hx : x%2=1
    · simp only [hx,decide_true,num_F,bits_odd]
      have ht : 2*T x=3*x+1 := by unfold T; split <;> omega
      rw [pow_succ]
      calc
        _ = 3^odds t (T x) * (2*T x) + 2*num (bits t (T x)) := by ring
        _ = _ := by rw [ht]; ring
    · have hx' : x%2=0 := by omega
      have ht : 2*T x=x := by unfold T; split <;> omega
      simp only [hx',Nat.add_zero,decide_false,reduceCtorEq,num_E]
      calc
        _ = 3^odds t (T x) * (2*T x) + 2*num (bits t (T x)) := by ring
        _ = _ := by rw [ht]

theorem bits_legal (t x : ℕ) : Legal (bits t x) (orbit T t x) := by
  rw [Legal,bits_len,bits_odd,expansion]
  exact Nat.ModEq.modulus_mul_add

theorem times_bound (t x : ℕ) :
    2^t * orbit T t x ≤ 2^(2 * odds t x) * x := by
  induction t generalizing x with
  | zero => simp [odds]
  | succ t ih =>
    rw [orbit_succ,pow_succ',mul_assoc,odds_first,Nat.mul_add,pow_add]
    apply (Nat.mul_le_mul_left 2 (ih (T x))).trans
    rw [← mul_assoc,mul_comm 2,mul_assoc,mul_assoc]
    apply Nat.mul_le_mul_left
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> norm_num [T,h] <;> omega

theorem fast_enough {x t : ℕ} (h : x < orbit T t x) : t < 2*odds t x := by
  by_contra! he
  have h' := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) he)
  exact (Nat.not_lt_of_ge ((times_bound t x).trans h'))
    (Nat.mul_lt_mul_of_pos_left h (by positivity))

def Arrives (m n y : ℕ) :=
  2*m ≤ y ∧ ∃ x t : ℕ, x < m ∧ odds t x ≤ n ∧ orbit T t x = y

theorem odd_source {m n y : ℕ} (hy : Arrives m n y) :
    ∃ x t, x < m ∧ x%2=1 ∧ t < 2*n ∧ odds t x ≤ n ∧ orbit T t x = y := by
  obtain ⟨hm,x,t,hx,ho,ht⟩ := hy
  induction t generalizing x with
  | zero => simp at ht; omega
  | succ t ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | he
    · rw [odds_first,he,Nat.add_zero] at ho
      rw [orbit_succ] at ht
      exact ih (T x) (by simp [T,he]; omega) ho ht
    · have h := fast_enough (by rw [ht]; omega : x < orbit T (t+1) x)
      exact ⟨x,t+1,hx,he,by omega,ho,ht⟩

theorem source_bound {m n : ℕ} {Y : Finset ℕ} (h : ∀ y ∈ Y, Arrives m n y) :
    Y.card ≤ (m/2)*(2*n) := by
  let f := fun p : ℕ × ℕ => orbit T p.2 (2*p.1+1)
  have hs : Y ⊆ ((range (m/2)) ×ˢ (range (2*n))).image f := by
    intro y hy
    obtain ⟨x,t,hx,he,hj,_,ht⟩ := odd_source (h y hy)
    apply mem_image.mpr
    exact ⟨(x/2,t),mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr hj⟩,
      by simp only [f,show 2*(x/2)+1=x by omega]; exact ht⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))
end Coverage
