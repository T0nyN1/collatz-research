import Coverage.FourthWidth
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.CoprimeAttack.Fourth

theorem ext_four_order_of (Arg0 : type_of% @cross_scale) {w x p q u v a : ℕ} (hx : ∀ i,w≤arcOdd x i) (hb : ∀ i,arcOdd x i≤4*w)
    (l : ArcLoop x p q) (h : crossZ x v < 2^a*crossZ x u) (n : ℕ) :
    crossZ x (v+n) < 2^a*crossZ x (u+n) := by
  have d := Arg0 l
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Nat.add_succ,d.step]
    unfold crossZ at ih ⊢
    rw [←mul_assoc,←pow_add] at ih
    have ho := four_order_step (show w ≤ arcOdd x (v+n) from hx _)
      (hb (u+n)) ih
    rw [pow_add] at ho
    linarith only [ho]

theorem ext_four_order {w x p q u v a : ℕ} (hx : ∀ i,w≤arcOdd x i) (hb : ∀ i,arcOdd x i≤4*w)
    (l : ArcLoop x p q) (h : crossZ x v < 2^a*crossZ x u) (n : ℕ) :
    crossZ x (v+n) < 2^a*crossZ x (u+n) :=
  ext_four_order_of cross_scale hx hb l h n


end
end Coverage.Direct
