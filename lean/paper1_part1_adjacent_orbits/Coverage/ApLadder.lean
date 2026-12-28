import Coverage.ApShift
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_ladder_of (P : type_of% @ap_pick) :
    ∀ {f : ℕ → ℝ} {d x y p : ℕ}, HPeriod f p → 0<d → x ≡ y [MOD p] →
      HNear (strand f d x) (strand f d y) := by
  intro f d x y p h hd hxy
  have hh (a k : ℕ) : HNear (strand f d a) (strand f d (a+p*k)) := by
    induction k with
    | zero => simpa using HNear.refl (strand f d a)
    | succ k ih =>
      rw [Nat.mul_succ,←add_assoc]
      apply ih.trans
      unfold HPeriod HNear at h
      unfold HNear strand
      have ht := P h hd (a+p*k)
      unfold strand at ht
      simpa only [add_assoc] using ht
  rcases le_total x y with h'|h'
  · obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' h').mp hxy
    rw [show y=x+p*i by omega]
    exact hh _ _
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' h').mp hxy.symm
  rw [show x=y+p*i by omega]
  exact (hh _ _).symm

theorem ap_ladder (h : HPeriod f p) (hd : 0<d) (hxy : x ≡ y [MOD p]) :
    HNear (strand f d x) (strand f d y) :=
  ap_ladder_of ap_pick h hd hxy

end
end Coverage.Shade
