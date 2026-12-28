import Coverage.ContactOdd
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem contact_one_of (A : type_of% @contact_odd) (B : type_of% @border_twelve)
    {x v g L : ℕ} (p : Meter x v g L) (hv : v%2=1) :
    (∃ a, 0<a ∧ (a+1)%12=8 ∧ Flank x (a+1) a (L+1)) ∧
      ∀ {a t}, 0<a → (a+1)%12=8 → Flank x (a+1) a t → L+1≤t := by
  have hh := A p hv
  rw [Nat.add_comm 1 L] at hh
  refine ⟨⟨6*v+1,by omega,by omega,hh⟩,?_⟩
  intro a t ha hm h
  obtain ⟨ht,_,he⟩ := B p ha (by omega) h
  omega

theorem contact_one {x v g L : ℕ} (p : Meter x v g L) (hv : v%2=1) :
    (∃ a, 0<a ∧ (a+1)%12=8 ∧ Flank x (a+1) a (L+1)) ∧
      ∀ {a t}, 0<a → (a+1)%12=8 → Flank x (a+1) a t → L+1≤t :=
  contact_one_of contact_odd border_twelve p hv

end
end Coverage.Direct
