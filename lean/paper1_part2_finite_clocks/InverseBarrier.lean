import Collatz.Basic.Defs

namespace InverseBarrier
open Collatz

/-- Short clock. Time zero is included. -/
def Bad (x : ℕ) := 0 < x ∧ ∀ n, orbit T n x ≠ 1

def LeastBad (m : ℕ) := Bad m ∧ ∀ x, Bad x → m ≤ x

theorem Bad.next {x : ℕ} (hx : Bad x) : Bad (T x) := by
  refine ⟨?_, fun n => hx.2 (n+1)⟩
  have := hx.1
  unfold T
  split <;> omega

theorem Bad.prev {x : ℕ} (hx : Bad (T x)) : Bad x := by
  constructor
  · have h := hx.1
    unfold T at h
    split at h <;> omega
  · rintro (_|n)
    · simp only [orbit_zero]
      rintro rfl
      exact hx.2 1 rfl
    · exact hx.2 n

theorem Bad.along {x : ℕ} (hx : Bad x) (t : ℕ) : Bad (orbit T t x) := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [orbit_succ']; exact ih.next

theorem Bad.doubles {y : ℕ} (hy : Bad y) (j : ℕ) : Bad (2^j*y) := by
  induction j with
  | zero => simpa using hy
  | succ j ih =>
    apply Bad.prev
    rw [pow_succ', mul_assoc]
    have h : T (2 * (2^j*y)) = 2^j*y := by unfold T; split <;> omega
    rwa [h]

theorem Bad.oddPrefix {z : ℕ} (hz : Bad z) (k q : ℕ) (he : z+1 = 3^k*q) :
    ∃ x, Bad x ∧ x+1 = 2^k*q ∧ orbit T k x = z := by
  induction k generalizing z q with
  | zero =>
    exact ⟨z, hz, by simpa using he, rfl⟩
  | succ k ih =>
    rw [pow_succ', mul_assoc] at he
    let a := 3^k*q
    let x := 2*a-1
    have ha : z+1 = 3*a := he
    have hx : x+1 = 2*a := by dsimp [x]; omega
    have hT : T x = z := by unfold T; split <;> omega
    have hb : Bad x := Bad.prev (hT ▸ hz : Bad (T x))
    have he' : x+1 = 3^k*(2*q) := by rw [mul_left_comm]; exact hx
    obtain ⟨w, hw, hwq, hwx⟩ := ih hb (2*q) he'
    refine ⟨w, hw, ?_, ?_⟩
    · rw [pow_succ, mul_assoc]; exact hwq
    · rw [orbit_succ', hwx, hT]

theorem barrier {m y : ℕ} (hm : LeastBad m) (hy : Bad y) (j k : ℕ)
    (h : 3^k ∣ 2^j*y + 1) : 3^k*(m+1) ≤ 2^k*(2^j*y+1) := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨x,hx,he,_⟩ := (hy.doubles j).oddPrefix k q hq
  have hmx := Nat.add_le_add_right (hm.2 x hx) 1
  rw [he] at hmx
  rw [hq, mul_left_comm (2^k)]
  exact Nat.mul_le_mul_left _ hmx

theorem heightBand {m y B : ℕ} (hm : LeastBad m) (hy : Bad y) (j k : ℕ)
    (hu : y < B*m) (hr : 2^k * (2^j * B) ≤ 3^k) : ¬ 3^k ∣ 2^j*y+1 := by
  intro h
  have h1 : 2^j * y + 1 ≤ 2^j * (B*m) := by
    have h2 := Nat.mul_le_mul_left (2^j) hu
    rw [Nat.mul_succ] at h2
    have : 0 < (2:ℕ)^j := by positivity
    omega
  have H := calc
    3^k*(m+1) ≤ 2^k*(2^j*y+1) := barrier hm hy j k h
    _ ≤ 2^k*(2^j*(B*m)) := Nat.mul_le_mul_left _ h1
    _ = 2^k*(2^j*B)*m := by ring
    _ ≤ 3^k*m := Nat.mul_le_mul_right _ hr
  rw [mul_add, mul_one] at H
  have : 0 < (3:ℕ)^k := by positivity
  omega

/-- Enumerate the four disjoint excluded residues at precision seven. -/
def blocked (i : Fin 274) : ℕ :=
  if i.val < 243 then 9*i.val+8
  else if i.val < 270 then 81*(i.val-243)+40
  else if i.val < 273 then 729*(i.val-270)+182
  else 820

theorem blocked_lt (i : Fin 274) : blocked i < 2187 := by
  unfold blocked; split_ifs <;> omega

theorem blocked_inj : Function.Injective blocked := by
  intro i j h
  unfold blocked at h
  split_ifs at h <;> omega

theorem avoid {m y : ℕ} (hm : LeastBad m) (hy : Bad y) (hu : y < 2*m)
    (i : Fin 274) : y % 2187 ≠ blocked i := by
  have h0 := heightBand hm hy 0 2 hu (by decide)
  have h1 := heightBand hm hy 1 4 hu (by decide)
  have h2 := heightBand hm hy 2 6 hu (by decide)
  have h3 := heightBand hm hy 3 7 hu (by decide)
  norm_num at h0 h1 h2 h3
  unfold blocked
  split_ifs <;> omega

theorem avoidAlong {m : ℕ} (hm : LeastBad m) (t : ℕ)
    (hu : orbit T t m < 2*m) (i : Fin 274) : orbit T t m % 2187 ≠ blocked i :=
  avoid hm (hm.1.along t) hu i

/-- A finite no-descent prefix does not imply the j=3 exclusion. -/
theorem shortPrefixFails :
    (∀ i : Fin 8, 431 ≤ orbit T i.val 431) ∧
    orbit T 7 431 = 820 ∧ 820 < 2 * 431 ∧
    820 % 9 ≠ 8 ∧ 820 % 81 ≠ 40 ∧ 820 % 729 ≠ 182 ∧ 820 % 2187 = 820 ∧
    3^7 ∣ 2^3 * 820 + 1 ∧
    2^7 * (2^3 * 820 + 1) < 3^7 * (431+1) ∧
    383 < 431 ∧ orbit T 10 383 = 820 := by decide

#print axioms shortPrefixFails
#print axioms barrier
#print axioms heightBand
#print axioms blocked_lt
#print axioms blocked_inj
#print axioms avoidAlong

end InverseBarrier
