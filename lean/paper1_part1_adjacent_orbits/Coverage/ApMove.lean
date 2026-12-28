import Coverage.ApShift
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_move_of (S : type_of% @ap_shift) :
    ∀ {f : ℕ → ℝ} {d x y : ℕ}, ApGood f d x → x ≡ y [MOD d] → ApGood f d y := by
  intro f d x y h he
  have hu (a k : ℕ) : ApGood f d (a+d*k) ↔ ApGood f d a := by
    unfold ApGood HPeriod HNear strand
    rw [←S (f:=fun n => f (d*n+a)-f (d*(n+1)+a)) k]
    simp only [Nat.mul_add,add_assoc,add_comm]
  rcases le_total x y with h'|h'
  · obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' h').mp he
    rw [show y=x+d*i by omega]
    exact (hu _ _).mpr h
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' h').mp he.symm
  rw [show x=y+d*i by omega] at h
  exact (hu _ _).mp h

theorem ap_move (h : ApGood f d x) (he : x ≡ y [MOD d]) : ApGood f d y :=
  ap_move_of ap_shift h he

end
end Coverage.Shade
