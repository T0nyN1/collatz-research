import Coverage.GateFull
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem gate_late_of (D : type_of% @gate_full) {x t u m : ℕ} (hx : 3*F t x<8*x+25)
    (h : F t x+5=8^(m+1)*u) (hc : u%8=5) :
    ∃ a i j, 0<a ∧ a<x ∧ j+t+2 ≤ i ∧ t+3*m+6 < i ∧ F i x=F j a := by
  obtain ⟨a,i,j,ha,hl,hb,he,hr⟩ := D hx h hc
  exact ⟨a,t+i,j,ha,hl,by omega,by omega,by rw [addF,he]⟩

theorem gate_late {x t u m : ℕ} (hx : 3*F t x<8*x+25)
    (h : F t x+5=8^(m+1)*u) (hc : u%8=5) :
    ∃ a i j, 0<a ∧ a<x ∧ j+t+2 ≤ i ∧ t+3*m+6 < i ∧ F i x=F j a :=
  gate_late_of gate_full hx h hc
end
end Coverage.Direct
