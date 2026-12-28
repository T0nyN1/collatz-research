import Coverage.ZeroDefect
import InverseOpt
namespace Coverage.Pay
open Collatz InverseBudget InverseOpt

theorem odd_block {x : ℕ} (ho : x%2=1) :
    orbit T (v2 (3*x+1)) x = Collatz.U x ∧ odds (v2 (3*x+1)) x = 1 := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (one_le_v2_of_odd ho))
  have h := U_spec x
  rw [ha,pow_succ',mul_assoc] at h
  have he : T x = 2^a * Collatz.U x := by unfold T;split <;>omega
  have aux (b z : ℕ) : orbit T b (2^b*z)=z ∧ odds b (2^b*z)=0 := by
    induction b with
    | zero => simp [odds]
    | succ b ih =>
      have ht : T (2*(2^b*z)) = 2^b*z := by unfold T;split <;>omega
      rw [pow_succ',mul_assoc,orbit_succ,odds_first,ht,Nat.mul_mod_right,add_zero]
      exact ih
  rw [ha,orbit_succ,odds_first,he,ho,(aux a _).2,zero_add]
  exact ⟨(aux a _).1,rfl⟩

theorem o_le {i j x : ℕ} (h : i ≤ j) : odds i x ≤ odds j x := by
  have he := odds_join i (j-i) x
  rw [Nat.add_sub_of_le h] at he
  omega

theorem locate_odd (y : ℕ → ℕ) (k : ℕ)
    (ho : ∀ i<k, y i%2=1) (he : ∀ i<k, y (i+1)=Collatz.U (y i)) :
    F (clock y k) (y 0) = y k ∧ odds (clock y k) (y 0) = k ∧
    ∀ i < clock y k, F i (y 0)%2=1 → ∃ j<k, i=clock y j ∧ F i (y 0) = y j := by
  induction k with
  | zero => simp [F,clock,odds]
  | succ k ih =>
    obtain ⟨h1,h2,h3⟩ := ih (fun i hi => ho _ (by omega)) (fun i hi => he _ (by omega))
    have hk := ho k (by omega)
    obtain ⟨ha,hb⟩ := odd_block hk
    have ht : odds (clock y (k+1)) (y 0)=k+1 := by
      rw [clock,odds_join,h2,show orbit T (clock y k) (y 0) = y k from h1,hb]
    refine ⟨?_,ht,?_⟩
    · rw [F,clock,orbit_join,show orbit T (clock y k) (y 0) = y k from h1,ha,he k (by omega)]
    intro i hi hm
    rcases lt_trichotomy i (clock y k) with h|h|h
    · obtain ⟨j,hj,hc⟩ := h3 i h hm
      exact ⟨j,by omega,hc⟩
    · exact ⟨k,by omega,h,by rw [h];exact h1⟩
    have hl := o_le (x:=y 0) (Nat.succ_le_of_lt h)
    have hu := o_le (x:=y 0) (Nat.succ_le_of_lt hi)
    unfold F at h1 hm
    rw [odds,h2,h1,hk] at hl
    rw [odds,hm,ht] at hu
    omega

theorem original_clock (y : ℕ → ℕ) (k : ℕ)
    (ho : ∀ i<k, y i%2=1) (he : ∀ i<k, y (i+1)=Collatz.U (y i))
    (hi : ∀ i < k, ∀ j < k, y i=y j → i=j) :
    F (clock y k) (y 0) = y k ∧ odds (clock y k) (y 0) = k ∧
    OddSimple (clock y k) (y 0) := by
  obtain ⟨h1,h2,h3⟩ := locate_odd y k ho he
  refine ⟨h1,h2,?_⟩
  intro i j hij hj hj' hij'
  obtain ⟨a,ha,h4,h5⟩ := h3 i (hij.trans hj) (by unfold F;rw [hij'];exact hj')
  obtain ⟨b,hb,h6,h7⟩ := h3 j hj hj'
  have h8 := hi a ha b hb (h5.symm.trans (hij'.trans h7))
  rw [h8] at h4
  omega
end Coverage.Pay
