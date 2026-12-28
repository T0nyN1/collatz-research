import Coverage.Limit
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

variable {α : Type} {f : ℕ → α} {N : ℕ}

/-- A label may follow either sign separately at each odd input. -/
def Steady (f : ℕ → α) :=
  (∀ n : ℕ, 0<n → f (2*n)=f n) ∧
  (∀ n : ℕ, f (2*n+1)=f (3*n+1) ∨ f (2*n+1)=f (3*n+2))

def Twins (f : ℕ → α) (N : ℕ) :=
  ∀ i, N ≤ i → i<6*N → f (3*i+1)=f (3*i+2)

def row (f : ℕ → α) (i : ℕ) := f (3*i+1)

def Aligned (g : ℕ → α) (N : ℕ) :=
  (∀ i, N ≤ i → i<3*N → g (2*i)=g i ∧ g (2*i+1)=g i) ∧
  (∀ i, N ≤ i → i<2*N → g (3*i)=g i ∧ g (3*i+1)=g i ∧ g (3*i+2)=g i)

theorem tint_digits (hf : Steady f) (ht : Twins f N) : Aligned (row f) N := by
  have odd : ∀ j, N≤j → j<6*N → row f j=f (2*j+1) := by
    intro j hl hu
    rcases hf.2 j with h|h
    · exact h.symm
    · exact (ht j hl hu).trans h.symm
  have bin : ∀ i, N ≤ i → i<3*N → row f (2*i)=row f i ∧ row f (2*i+1)=row f i := by
    intro i hl hu
    unfold row
    constructor
    · rw [ht (2*i) (by omega) (by omega),show 3*(2*i)+2=2*(3*i+1) by omega,
        hf.1 _ (by omega)]
    · rw [show 3*(2*i+1)+1=2*(3*i+2) by omega,hf.1 _ (by omega),ht i hl (by omega)]
  refine ⟨bin,?_⟩
  intro i hl hu
  have a : row f (3*i)=row f i := by
    rw [odd (3*i) (by omega) (by omega), show 2*(3*i)+1=3*(2*i)+1 by omega]
    exact (bin i hl (by omega)).1
  have b : row f (3*i+2)=row f i := by
    rw [odd (3*i+2) (by omega) (by omega),show 2*(3*i+2)+1=3*(2*i+1)+2 by omega,
      ←ht (2*i+1) (by omega) (by omega)]
    exact (bin i hl (by omega)).2
  refine ⟨a,?_,b⟩
  have pair := bin ((3*i+1)/2) (by omega) (by omega)
  rcases Nat.mod_two_eq_zero_or_one (3*i+1) with h|h
  · rw [show 2*((3*i+1)/2)=3*i+1 by omega,show 3*i+1+1=3*i+2 by omega] at pair
    exact (pair.1.trans pair.2.symm).trans b
  · rw [show 2*((3*i+1)/2)=3*i by omega] at pair
    exact (pair.2.trans pair.1.symm).trans a

end
end Coverage.Shade
