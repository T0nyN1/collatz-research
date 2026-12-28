import Coverage.ApSeven
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_even (hf : Preserved f) (h : ApGood f (d*2) x) :
    (∀ y, x=2*y → ApGood f d y) ∧ (∀ y, x=2*y+1 → ApGood f (3*d) (3*y+2)) := by
  constructor
  · rintro y rfl
    have he : strand f (d*2) (2*y)=strand f d y := by
      funext n
      unfold strand
      rw [show d*2*n+2*y=2*(d*n+y) by ring,hf.fold_two]
    unfold ApGood at *
    rwa [he] at h
  rintro y rfl
  have he : strand f (d*2) (2*y+1)=strand f (3*d) (3*y+2) := by
    funext n
    unfold strand
    rw [show d*2*n+(2*y+1)=2*(d*n+y)+1 by ring,
        show 3*d*n+(3*y+2)=3*(d*n+y)+2 by ring]
    exact hf.short_odd _
  unfold ApGood at *
  rwa [he] at h

end
end Coverage.Shade
