import Coverage.SidSum
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
def sidPrev (p q r : ℕ) : ℕ := if r+p < 2*q then r+p-q else r+p-2*q

def sidBack (p q : ℕ) : ℕ → ℕ
  | 0 => q-1
  | i+1 => sidPrev p q (sidBack p q i)

def SidHot (p q i : ℕ) : Prop := sidBack p q i + p < 2*q

theorem sid_prev {p q r : ℕ} (b : ArcBand p q) (hr : r < q) :
    sidPrev p q r < q ∧ arcJump p q (sidPrev p q r) = r ∧
    (p ≤ q+sidPrev p q r ↔ r+p < 2*q) := by
  have := b.low
  have := b.high
  unfold sidPrev arcJump
  split_ifs <;> omega

theorem sid_back_lt {p q : ℕ} (b : ArcBand p q) (i : ℕ) : sidBack p q i < q := by
  induction i with
  | zero => rw [sidBack]; have := b.size; omega
  | succ i ih => exact (sid_prev b ih).1

theorem sid_back_step {p q : ℕ} (b : ArcBand p q) (i : ℕ) :
    arcJump p q (sidBack p q (i+1)) = sidBack p q i ∧
      (p ≤ q+sidBack p q (i+1) ↔ SidHot p q i) :=
  (sid_prev b (sid_back_lt b i)).2

theorem sid_back {p q : ℕ} (b : ArcBand p q) :
    ¬ SidHot p q 0 ∧ (∀ i, SidHot p q i → ¬ SidHot p q (i+1)) ∧
    ∀ i, ∃ j, i ≤ j ∧ j < i+3 ∧ SidHot p q j := by
  have := b.low
  have := b.high
  have := b.size
  refine ⟨?_,?_,?_⟩
  · unfold SidHot
    rw [sidBack]
    omega
  · intro i hi
    unfold SidHot at *
    rw [sidBack,sidPrev,ite_eq_left hi]
    omega
  intro i
  by_cases h : SidHot p q i
  · exact ⟨i,by omega,by omega,h⟩
  by_cases h' : SidHot p q (i+1)
  · exact ⟨i+1,by omega,by omega,h'⟩
  refine ⟨i+2,by omega,by omega,?_⟩
  have hm := sid_back_lt b i
  unfold SidHot at *
  have h₁ : sidBack p q (i+1) = sidBack p q i+p-2*q := by
    rw [sidBack,sidPrev,ite_eq_right h]
  rw [sidBack,sidPrev,ite_eq_right h']
  omega
end
end Coverage.Direct
