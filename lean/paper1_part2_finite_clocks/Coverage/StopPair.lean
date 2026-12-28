import Coverage.StopSeed
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable (w : StopWalk d x p s a)

def symmetricMove (a b c : ℕ) :=
  (b=a ∧ c=a) ∨ (b+1=a ∧ c=a+1) ∨ (c+1=a ∧ b=a+1)

theorem pair_arithmetic {A B C D U V y a : ℕ} (hu : A+B=1) (hv : C+D=1)
    (hp : Pay.width U V=a+y) (hy : 0<y) :
    symmetricMove y (Pay.width (U+A) (V+C)-a) (Pay.width (U+B) (V+D)-a) := by
  have h1 : U≠V := by unfold Pay.width at hp;omega
  by_cases he : A=C
  · have hf : B=D := by omega
    rw [he,hf]
    apply Or.inl
    unfold Pay.width at *
    constructor <;> omega
  apply Or.inr
  rcases lt_or_gt_of_ne h1 with h|h <;> rcases lt_or_gt_of_ne he with g|g
  · right;unfold Pay.width at *;constructor <;> omega
  · left;unfold Pay.width at *;constructor <;> omega
  · left;unfold Pay.width at *;constructor <;> omega
  · right;unfold Pay.width at *;constructor <;> omega

theorem stop_pair_of (H : type_of% @stop_seed) (F0 : type_of% @clock_flip) :
    ∀ {d x p a t s : ℕ}, ∀ w : StopWalk d x p s a, Odd d → s≤t → ∀ n,
      symmetricMove (atStop w t n) (atStop w (t+1) n) (atStop w (t+1) (n+2^t)) := by
  intro d x p a t s w hd ht n
  rw [(H w).2.2.1 _ ht,(H w).2.2.1 _ ht,(H w).2.2.2 _ ht]
  split
  next h => exact Or.inl ⟨h.symm,h.symm⟩
  next h =>
    obtain ⟨e1,h1⟩ := F0 hd t (d*n+x)
    obtain ⟨e2,h2⟩ := F0 hd t (d*(n+p)+x)
    have hy := Nat.pos_of_ne_zero h
    unfold weightGap
    rw [show d*(n+2^t)+x=d*n+x+2^t*d by ring,
      show d*(n+2^t+p)+x=d*(n+p)+x+2^t*d by ring]
    simp only [step_count,e1,e2]
    exact pair_arithmetic (by omega) (by omega) ((H w).2.1 t ht n hy) hy

theorem stop_pair (hd : Odd d) (ht : s≤t) (n : ℕ) :
    symmetricMove (atStop w t n) (atStop w (t+1) n) (atStop w (t+1) (n+2^t)) :=
  stop_pair_of stop_seed clock_flip w hd ht n

end
end Coverage.Shade
