import Coverage.ContactUpper
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem contact_tight_of (U : type_of% @contact_upper) (M : type_of% @meter_large) (B : type_of% @border_twelve)
    {x v g L : ℕ} (p : Meter x v g L) :
    (∃ a, 0<a ∧ a%2=0 ∧ Flank x (a+1) a (L+3)) ∧
    ∀ {a t}, 0<a → a%2=0 → Flank x (a+1) a t → L+3≤t := by
  have hv := (M p.least p.side).1
  have hu := U p
  rw [Nat.add_comm 3 L] at hu
  refine ⟨⟨8*v,by omega,by omega,hu⟩,?_⟩
  intro a t ha he h
  exact (B p ha (by omega) h).2.1 he

theorem contact_tight {x v g L : ℕ} (p : Meter x v g L) :
    (∃ a, 0<a ∧ a%2=0 ∧ Flank x (a+1) a (L+3)) ∧
    ∀ {a t}, 0<a → a%2=0 → Flank x (a+1) a t → L+3≤t :=
  contact_tight_of contact_upper meter_large border_twelve p

end
end Coverage.Direct
