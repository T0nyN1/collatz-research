import Coverage.ThirdEscape
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def RangeBound (w x : ℕ) := ∀ i, w≤arcOdd x i ∧ arcOdd x i<3*w

theorem range_order_of (C : type_of% @cross_scale)
    {w x p q u v a : ℕ} (hR : RangeBound w x) (l : ArcLoop x p q)
    (h : crossZ x v < 2^a*crossZ x u) (n : ℕ) :
    crossZ x (v+n) < 2^a*crossZ x (u+n) := by
  have d := C l
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Nat.add_succ,d.step]
    unfold crossZ at ih ⊢
    rw [←mul_assoc,←pow_add] at ih
    have ho := third_order_step (hR (v+n)).1 (hR (u+n)).2 ih
    rw [pow_add] at ho
    linarith only [ho]

theorem range_order {w x p q u v a : ℕ} (hR : RangeBound w x) (l : ArcLoop x p q)
    (h : crossZ x v < 2^a*crossZ x u) (n : ℕ) :
    crossZ x (v+n) < 2^a*crossZ x (u+n) :=
  range_order_of cross_scale hR l h n

end
end Coverage.Direct
