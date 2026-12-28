import Coverage.DwellExit
import Coverage.ShadeRing
-- T307 (public copy): imports added (no longer provided through a pruned import chain)
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

/-- A periodic initial decision and a constant absorbing lower barrier. -/
structure StopWalk (d x p s a : ℕ) where
  gate : ℕ → Prop
  repeatGate : ∀ n, gate (n+2^s) ↔ gate n

variable (w : StopWalk d x p s a)

def permitted (t n : ℕ) :=
  w.gate n ∧ ∀ i, s ≤ i → i ≤ t → a<weightGap d x p i n

def atStop (t n : ℕ) :=
  if permitted w t n then weightGap d x p t n-a else 0

theorem binary_period {α : Type*} (f : ℕ → α)
    (h : ∀ n, f (n+2^i)=f n) (hi : i ≤ t) (n : ℕ) : f (n+2^t)=f n := by
  induction t, hi using Nat.le_induction generalizing n with
  | base => exact h n
  | succ t _ ih => rw [two_next,←add_assoc,ih,ih]

theorem gap_period (d x p t n : ℕ) :
    weightGap d x p t (n+2^t)=weightGap d x p t n := by
  unfold weightGap
  rw [show d*(n+2^t)+x=d*n+x+2^t*d by ring,
    show d*(n+2^t+p)+x=d*(n+p)+x+2^t*d by ring,
    (FirstMerge.shift t _ d).2,(FirstMerge.shift t _ d).2]

theorem permit_lift (ht : s≤t) (n : ℕ) :
    permitted w t (n+2^t) ↔ permitted w t n := by
  have hg := binary_period w.gate (fun i => propext (w.repeatGate i)) ht n
  unfold permitted
  rw [hg]
  apply and_congr_right
  intro _
  constructor
  · intro hh i hi hx
    rw [←binary_period (weightGap d x p i) (gap_period _ _ _ _) hx n]
    exact hh i hi hx
  intro hh i hi hx
  rw [binary_period (weightGap d x p i) (gap_period _ _ _ _) hx n]
  exact hh i hi hx

theorem stop_start (n : ℕ) :
    atStop w s n=if w.gate n then weightGap d x p s n-a else 0 := by
  unfold atStop
  have h : permitted w s n ↔ w.gate n ∧ a<weightGap d x p s n := by
    refine ⟨fun hp => ⟨hp.1,hp.2 s le_rfl le_rfl⟩,fun hp => ⟨hp.1,?_⟩⟩
    intro i hi he
    rw [show i=s by omega]
    exact hp.2
  rw [h]
  by_cases hg : w.gate n
  · simp only [hg,true_and,ite_true]
    split <;> omega
  simp [hg]

theorem stop_positive (ht : s≤t) (n : ℕ) :
    0<atStop w t n ↔ permitted w t n := by
  unfold atStop
  split
  next hp => exact iff_of_true (Nat.sub_pos_of_lt (hp.2 t ht le_rfl)) hp
  next hp => simp [hp]

theorem stop_value (ht : s≤t) (hn : 0<atStop w t n) :
    weightGap d x p t n=a+atStop w t n := by
  have h := (stop_positive w ht n).mp hn
  rw [atStop,ite_eq_left h,Nat.add_sub_of_le (h.2 t ht le_rfl).le]

theorem stop_move (ht : s≤t) (n : ℕ) :
    atStop w (t+1) n=if atStop w t n=0 then 0 else weightGap d x p (t+1) n-a := by
  have h : permitted w (t+1) n ↔ permitted w t n ∧ a<weightGap d x p (t+1) n := by
    constructor
    · intro hp
      exact ⟨⟨hp.1,fun i hi hx => hp.2 i hi (by omega)⟩,hp.2 _ (by omega) le_rfl⟩
    intro hp
    refine ⟨hp.1.1,?_⟩
    intro i hi hx
    rcases eq_or_lt_of_le hx with he|he
    · rw [he];exact hp.2
    exact hp.1.2 i hi (by omega)
  rw [atStop,h,←stop_positive w ht n]
  split_ifs <;> omega

theorem stop_period (ht : s≤t) (n : ℕ) : atStop w t (n+2^t)=atStop w t n := by
  unfold atStop
  rw [permit_lift w ht,gap_period]

theorem stop_seed :
    (∀ n, atStop w s n=if w.gate n then weightGap d x p s n-a else 0) ∧
    (∀ t, s≤t → ∀ n, 0<atStop w t n → weightGap d x p t n=a+atStop w t n) ∧
    (∀ t, s≤t → ∀ n, atStop w (t+1) n=
      if atStop w t n=0 then 0 else weightGap d x p (t+1) n-a) ∧
    (∀ t, s≤t → ∀ n, atStop w t (n+2^t)=atStop w t n) :=
  ⟨stop_start w,fun _ h _ => stop_value w h,fun _ => stop_move w,fun _ => stop_period w⟩

end
end Coverage.Shade
