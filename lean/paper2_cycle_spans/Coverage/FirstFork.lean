import Coverage.StrictGain
import Coverage.Protect
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
/-- The first complete odd run, including the possibility of length zero. -/
def FirstEven (x r : ℕ) := F r x % 2 = 0 ∧ ∀ i < r, F i x % 2 = 1

theorem first_even (x : ℕ) : ∃ r, FirstEven x r := by
  classical
  have e := even_exists x
  refine ⟨Nat.find e, Nat.find_spec e, ?_⟩
  intro i hi
  have := Nat.find_min e hi
  omega

/-- The two first-fork identities from rStation 450 v1, Section 2.2. -/
theorem first_fork {x r : ℕ} (hx : 1 < x) (ho : x % 2 = 1) (h : FirstEven x r) :
    2^r ≤ x+1 ∧
    ((F r x % 4 = 0 ∧ F (r+1) (x/2) = F (r+2) x) ∨
     (F r x % 4 = 2 ∧ F (r+3) (2*x+1) = F (r+2) x)) := by
  have hd := odd_power x r h.2
  refine ⟨Nat.le_of_dvd (by omega) hd, ?_⟩
  obtain ⟨u,hu⟩ := hd
  have hy := (Guard.climb hu).1
  have he := h.1
  by_cases hc : F r x % 4 = 0
  · refine Or.inl ⟨hc, ?_⟩
    cases r with
    | zero => change x%2=0 at he; omega
    | succ i =>
      have hv : x/2+1 = 2^i*u := by rw [pow_succ',mul_assoc] at hu; omega
      have hz := (Guard.climb hv).1
      rw [pow_succ',mul_assoc] at hy
      rw [addF i 2, addF (i+1) 2]
      change T (T (F i (x/2))) = T (T (F (i+1) x))
      unfold T
      split_ifs <;> omega
  · refine Or.inr ⟨by omega, ?_⟩
    have hv : 2*x+1+1 = 2^(r+1)*u := by rw [pow_succ',mul_assoc]; omega
    have hz := (Guard.climb hv).1
    rw [pow_succ',mul_assoc] at hz
    rw [show r+3=r+1+2 from rfl,addF (r+1) 2,addF r 2]
    change T (T (F (r+1) (2*x+1))) = T (T (F r x))
    unfold T
    split_ifs <;> omega
end
end Coverage.Direct
