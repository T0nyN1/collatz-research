import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Basic definitions

The basic definitions shared by the formalization. All definitions are over the natural
numbers or the integers; no real-valued thresholds are used. Boundary cases (input 0, the
empty word, empty intervals) are handled here once.
-/

namespace Collatz

/-- The original Collatz map. `collatz 0 = 0`. -/
def collatz (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The short map `T`: halve an even number, send an odd `x` to `(3x+1)/2`. `T 0 = 0`. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The 2-adic valuation, with the convention `v2 0 = 0` so that it is defined on all of ℕ. -/
def v2 (n : ℕ) : ℕ :=
  if h : 0 < n ∧ n % 2 = 0 then v2 (n / 2) + 1 else 0
decreasing_by omega

/-- The accelerated odd map `U`. For a positive odd `y`, `U y = (3y+1)/2^(v2 (3y+1))`. -/
def U (y : ℕ) : ℕ := (3 * y + 1) / 2 ^ v2 (3 * y + 1)

/-- Orbits: `orbit f k x` is the result of iterating `f` `k` times on `x`. -/
def orbit (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | (k + 1), x => orbit f k (f x)

@[simp] theorem orbit_zero (f : ℕ → ℕ) (x : ℕ) : orbit f 0 x = x := rfl

theorem orbit_succ (f : ℕ → ℕ) (k x : ℕ) : orbit f (k + 1) x = orbit f k (f x) := rfl

theorem orbit_succ' (f : ℕ → ℕ) (k x : ℕ) : orbit f (k + 1) x = f (orbit f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [orbit_succ, ih, orbit_succ]

/-! ## Basic properties of `v2` -/

@[simp] theorem v2_zero : v2 0 = 0 := by rw [v2]; simp

theorem v2_odd {n : ℕ} (h : n % 2 = 1) : v2 n = 0 := by
  rw [v2]; simp; omega

theorem v2_even {n : ℕ} (hn : 0 < n) (h : n % 2 = 0) : v2 n = v2 (n / 2) + 1 := by
  rw [v2]; simp [hn, h]

/-- `2 ^ v2 n` divides `n`. -/
theorem pow_v2_dvd : ∀ n : ℕ, 2 ^ v2 n ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rcases Nat.even_or_odd n with he | ho
      · have h2 : n % 2 = 0 := Nat.even_iff.mp he
        have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
        obtain ⟨c, hc⟩ := ih (n / 2) hlt
        rw [v2_even hn h2, pow_succ]
        refine ⟨c, ?_⟩
        set k := 2 ^ v2 (n / 2) with hk
        calc n = 2 * (n / 2) := by omega
          _ = 2 * (k * c) := by rw [hc]
          _ = k * 2 * c := by ring
      · have h2 : n % 2 = 1 := Nat.odd_iff.mp ho
        rw [v2_odd h2]; simp

/-- Dividing out `2 ^ v2 n` leaves an odd number (for positive `n`). -/
theorem odd_div_pow_v2 {n : ℕ} (hn : 0 < n) : (n / 2 ^ v2 n) % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with he | ho
    · have h2 : n % 2 = 0 := Nat.even_iff.mp he
      have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
      have hpos : 0 < n / 2 := by omega
      have := ih (n / 2) hlt hpos
      rw [v2_even hn h2, pow_succ, mul_comm (2 ^ v2 (n / 2)) 2, ← Nat.div_div_eq_div_mul]
      exact this
    · have h2 : n % 2 = 1 := Nat.odd_iff.mp ho
      rw [v2_odd h2]; simpa using h2

/-- For positive `y`, `U y` is odd. -/
theorem U_odd {y : ℕ} (hy : 0 < y) : (U y) % 2 = 1 := by
  have h : 0 < 3 * y + 1 := by omega
  simpa [U] using odd_div_pow_v2 h

theorem U_pos {y : ℕ} (hy : 0 < y) : 0 < U y := by
  have := U_odd hy
  omega

/-- The defining identity of `U`: `2 ^ v2 (3y+1) * U y = 3y + 1`. -/
theorem U_spec (y : ℕ) : 2 ^ v2 (3 * y + 1) * U y = 3 * y + 1 := by
  have h := pow_v2_dvd (3 * y + 1)
  rw [U, Nat.mul_div_cancel' h]

/-- For odd `y`, `v2 (3y+1) ≥ 1`. -/
theorem one_le_v2_of_odd {y : ℕ} (hy : y % 2 = 1) : 1 ≤ v2 (3 * y + 1) := by
  have hpos : 0 < 3 * y + 1 := by omega
  have heven : (3 * y + 1) % 2 = 0 := by omega
  rw [v2_even hpos heven]
  omega

/-! ## Affine expansion

A parity word `w = [v 0, …, v (k-1)]` sends a starting point `y₀` to `y_k` with
`2 ^ (∑ w) * y_k = 3 ^ k * y₀ + (numerator)`. The recursion for the numerator is given below. -/

/-- The weight of a word (total number of halvings). The empty word has weight 0. -/
def wsum : List ℕ → ℕ
  | [] => 0
  | v :: w => v + wsum w

@[simp] theorem wsum_nil : wsum [] = 0 := rfl
@[simp] theorem wsum_cons (v : ℕ) (w : List ℕ) : wsum (v :: w) = v + wsum w := rfl

/-- The numerator of the affine expansion (accumulated from the end):
`numAux [v₀,…,v_{k-1}] = ∑_{j<k} 3^{k-1-j} * 2^{v₀+⋯+v_{j-1}}`. -/
def numAux : List ℕ → ℕ
  | [] => 0
  | v :: w => 3 ^ w.length + 2 ^ v * numAux w

@[simp] theorem numAux_nil : numAux [] = 0 := rfl
@[simp] theorem numAux_cons (v : ℕ) (w : List ℕ) :
    numAux (v :: w) = 3 ^ w.length + 2 ^ v * numAux w := rfl

end Collatz
