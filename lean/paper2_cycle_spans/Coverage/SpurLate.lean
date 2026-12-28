import Coverage.SpurResult
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


theorem spur_late_of (A : type_of% @spur_result)
    {x t m u : ℕ} (hx : 3*F t x<4*x+5)
    (h : F t x+5=8^(m+1)*u) (hu : u%2=1) :
    (∃ a i j,0<a ∧ a<x ∧ t ≤ i ∧ F i x=F j a) ∨ SpurShape (F (t+3*(m+1)) x) := by
  rw [addF]
  rcases A hx h hu with ⟨i,a,ha,hl,j,he⟩|h'
  · exact Or.inl ⟨a,t+i,j,ha,hl,by omega,by rw [addF,he]⟩
  exact Or.inr h'

theorem spur_late {x t m u : ℕ} (hx : 3*F t x<4*x+5)
    (h : F t x+5=8^(m+1)*u) (hu : u%2=1) :
    (∃ a i j,0<a ∧ a<x ∧ t ≤ i ∧ F i x=F j a) ∨ SpurShape (F (t+3*(m+1)) x) :=
  spur_late_of spur_result hx h hu

end
end Coverage.Direct
