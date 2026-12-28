import Coverage.DwellFlat
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem dwell_exit_of (B : type_of% @dwell_flat) (P : type_of% @dwell_lift) :
    ∀ {d x p n j t : ℕ}, Odd d → 0<j →
      (∀ i ≤ waitSpan j, weightGap d x p (t+i) n=j) →
      ¬(∀ i ≤ waitSpan j, weightGap d x p (t+i) (n+2^t)=j) := by
  intro d x p n j t hd hj h1 h2
  exact P hd hj (h1 0 (Nat.zero_le _)) (B h1) (B h2)

theorem dwell_exit (hd : Odd d) (hj : 0<j)
    (h1 : ∀ i ≤ waitSpan j, weightGap d x p (t+i) n=j) :
    ¬(∀ i ≤ waitSpan j, weightGap d x p (t+i) (n+2^t)=j) :=
  dwell_exit_of dwell_flat dwell_lift hd hj h1

end
end Coverage.Shade
