import Coverage.FourAvoid
import Coverage.FourVisitor
import Coverage.FourCost
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem four_family_of (L : type_of% @four_lift) (D : type_of% @four_avoid)
    (E : type_of% @four_early) (V : type_of% @four_visitor)
    (C : type_of% @four_cost) :
    ∀ R N : ℕ, ∃ x u, N<x ∧ x=3^R*u ∧ u%3=1 ∧ x%16=11 ∧
      (∀ i w : ℕ, x=3^i*w → ¬3∣4^i*w+1) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 → x<F i x) ∧
      (∃ a, 0<a ∧ a<x ∧ F (3*R+15) a=F 4 x) ∧
      (∀ a s, a<x → F s a=F 4 x → R+4≤odds s a) := by
  intro R N
  obtain ⟨u,hu,hr,hd⟩ := L R (R+7) N
  obtain ⟨hm,hv⟩ := D (K:=R+6) hd
  have hx : u≤3^R*u := by
    simpa using Nat.mul_le_mul_right u (show 1≤3^R from one_le_pow₀ (by decide))
  exact ⟨_,u,hu.trans_le hx,rfl,hm,hr,hv,(E hr).2.1,V rfl hr hd,
    fun _ _ ha he => C (R:=R) (u:=u) rfl hr ha he⟩

theorem four_family :
    ∀ R N : ℕ, ∃ x u, N<x ∧ x=3^R*u ∧ u%3=1 ∧ x%16=11 ∧
      (∀ i w : ℕ, x=3^i*w → ¬3∣4^i*w+1) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 → x<F i x) ∧
      (∃ a, 0<a ∧ a<x ∧ F (3*R+15) a=F 4 x) ∧
      (∀ a s, a<x → F s a=F 4 x → R+4≤odds s a) :=
  four_family_of four_lift four_avoid four_early four_visitor four_cost
end
end Coverage.Direct
