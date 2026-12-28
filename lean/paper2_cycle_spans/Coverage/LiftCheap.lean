import Coverage.TrioHalf
import Coverage.LiftStrike
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.RayAttack.Large.Half

def LiftVisit (x N : ℕ) (y : ℕ → ℕ) : Prop :=
  ∃ a, 0<a ∧ a<x ∧ ∃ i≤N, ∃ j≤4, F j a=y i

structure LiftRules (x N : ℕ) (y e : ℕ → ℕ) : Prop extends Segment x N y e where
  cap : ∀ i<N, e i≤3
  high : ∀ i<N, e i=3 → 4*x<y i
  strike : ∀ i, i+2<N → e i=1 → e (i+1)=1 → e (i+2)≠3

theorem lift_cheap_of (C : type_of% @gap_cap) (S : type_of% @lift_strike)
    {x N : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (h : ¬ LiftVisit x N y) :
    LiftRules x N y e := by
  refine ⟨H,fun i hi => C H hi,?_,?_⟩
  · intro i hi he
    by_contra! hu
    have hd := (H.step i hi).2
    have ha := H.hx
    have hy := (H.band i hi.le).1
    rw [he] at hd
    norm_num at hd
    refine h ⟨y i/4,by omega,by omega,i+1,hi,1,by decide,?_⟩
    change T (y i/4)=_
    unfold T
    split <;>omega
  intro i hi hp hq hr
  have h₁ := (H.step i (by omega)).2
  have h₂ := (H.step (i+1) (by omega)).2
  have h₃ := (H.step (i+2) hi).2
  rw [hp] at h₁; rw [hq] at h₂; rw [hr] at h₃
  obtain ⟨hu,hv,_,hw⟩ := S H.hx (H.band i (by omega)).1
    (H.band (i+2) hi.le).2.1 h₁ h₂ h₃
  exact h ⟨_,hu,hv,i+3,hi,4,le_rfl,hw⟩

theorem lift_cheap {x N : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e)
    (h : ¬ LiftVisit x N y) : LiftRules x N y e :=
  lift_cheap_of gap_cap lift_strike H h

theorem lift_step {x N : ℕ} {y e : ℕ → ℕ} (H : LiftRules x N y e) {i : ℕ} (hi : i<N) :
    (e i=1 ∧ 2*y (i+1)=3*y i+1) ∨ (e i=2 ∧ 4*y (i+1)=3*y i+1) ∨
    (e i=3 ∧ 8*y (i+1)=3*y i+1 ∧ 4*x<y i) := by
  obtain ⟨ha,hb⟩ := H.step i hi
  have hc := H.cap i hi
  rcases (show e i=1 ∨ e i=2 ∨ e i=3 by omega) with h|h|h
  · left;rw [h] at hb; exact ⟨h,hb⟩
  · right;left;rw [h] at hb;exact ⟨h,hb⟩
  right;right;rw [h] at hb;exact ⟨h,hb,H.high i hi h⟩
end
end Coverage.Direct
