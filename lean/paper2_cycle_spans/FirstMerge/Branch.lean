import Collatz.Basic.Defs
import InverseOpt
-- T289 (audit copy): import block pruned; removed: Drift
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FirstMerge
open Collatz InverseOpt InverseBudget Finset

/-- The indices t denote the edges t -> t+1 of the primary path.
    The second path has E+1 steps, the final input is required to differ. -/
structure Branch (x t a E : ℕ) : Prop where
  arrival : F (E+1) a = F (t+1) x
  other : F E a ≠ F t x

abbrev Fresh (x : ℕ) := Function.Injective (fun t => F t x)

variable {x i j a b e f s : ℕ}

theorem addF (m n z : ℕ) : F (m+n) z=F n (F m z) := by
  induction m generalizing z with
  | zero => simp [F]
  | succ m ih =>
    rw [Nat.succ_add]; exact ih (T z)

theorem follow {u v : ℕ} (eq : F u a=F v b) (k : ℕ) :
    F (u+k) a=F (v+k) b := by rw [addF,addF v,eq]

theorem posT {y : ℕ} (hy : 0<y) : 0<T y := by unfold T; split <;> omega

theorem Branch.positive (r : Branch x i a e) (p : 0<x) : 0<a := by
  have high (t : ℕ) : 0<F t x := by
    induction t with
    | zero => exact p
    | succ t ih =>
      unfold F at *
      rw [orbit_succ']; exact posT ih
  have zero (t : ℕ) : F t 0=0 := by
    induction t with
    | zero => rfl
    | succ t ih => unfold F at *; rw [orbit_succ',ih]; rfl
  by_contra! h
  have eq := r.arrival
  rw [show a=0 by omega,zero] at eq
  exact (high (i+1)).ne eq

/-- An alternative path cannot touch the primary trajectory strictly
    before its designated arrival when that trajectory has no repeat. -/
theorem Branch.outside (r : Branch x i a e) (inj : Fresh x) (hs : s≤e) (t : ℕ) :
    F s a ≠ F t x := by
  intro eq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  have same := follow eq k
  have next := follow same 1
  rw [r.arrival] at next
  have pos := inj next
  change i+1=t+k+1 at pos
  exact r.other (by rwa [show i=t+k by omega])

theorem no_shared (r : Branch x i a e) (t : Branch x j b f) (inj : Fresh x)
    (hi : s≤e) (hj : s≤f) (eq : F s a=F s b) : i=j := by
  rcases lt_trichotomy e f with h|h|h
  · have u := follow eq (e+1-s)
    rw [Nat.add_sub_of_le (by omega : s≤e+1),r.arrival] at u
    exact (t.outside inj h (i+1) u.symm).elim
  · subst f
    have u := follow eq (e+1-s)
    rw [Nat.add_sub_of_le (by omega : s≤e+1),r.arrival,t.arrival] at u
    exact Nat.succ.inj (inj u)
  · have u := follow eq (f+1-s)
    rw [Nat.add_sub_of_le (by omega : s≤f+1),t.arrival] at u
    exact (r.outside inj h (j+1) u).elim

/-- Truncating the remaining time at s supplies the only extra coordinate
    we need to separate short paths and long paths. -/
theorem distinguish (r : Branch x i a e) (t : Branch x j b f) (inj : Fresh x)
    (bucket : min e s=min f s) (eq : F s a=F s b) : i=j := by
  by_cases h : s≤e
  · exact no_shared r t inj h (by omega) eq
  have same : f=e := by omega
  subst f
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show e+1≤s by omega)
  rw [hk,addF,addF (e+1) k b,r.arrival,t.arrival,←addF,←addF] at eq
  have := inj eq
  change i+1+k=j+1+k at this
  omega

#print axioms Branch.outside
#print axioms distinguish
end FirstMerge
