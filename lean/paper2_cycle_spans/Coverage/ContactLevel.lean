import Coverage.ContactLimit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem contact_level_of (A : type_of% @contact_limit)
    {x v g L : ℕ} (p : Meter x v g L) {i j : ℕ} (hi : 0 < i) (hj : 0<j)
    (he : i≤j+3 ∨ v%24≠0) :
    F i (9*v+2)+1≠F j v ∧ F j v+1≠F i (9*v+2) := by
  constructor
  · intro h
    obtain ⟨_,_,_,hv,hn⟩ := A p hi hj (Or.inl h)
    omega
  intro h
  obtain ⟨_,_,_,hv,hn⟩ := A p hi hj (Or.inr h)
  omega

theorem contact_level {x v g L : ℕ} (p : Meter x v g L) {i j : ℕ} (hi : 0 < i) (hj : 0<j)
    (he : i≤j+3 ∨ v%24≠0) :
    F i (9*v+2)+1≠F j v ∧ F j v+1≠F i (9*v+2) :=
  contact_level_of contact_limit p hi hj he

end
end Coverage.Direct
