import Coverage.TurnRow
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def TurnPass (v t e : ℕ) : Prop :=
  ∃ n c p b k r, TurnCell n c p b ∧ v=2^n*k+c ∧ t=n+(r+2) ∧ TurnEven (3^p*k+b) r e

theorem turn_step_of (L : type_of% @turn_row) (G : type_of% @turn_gate)
    {v t e : ℕ} (h : TurnPass v t e) :
    0<t ∧ ((e%4=2 ∧ F t (9*v+2)=F t v) ∨
      (e%4=0 ∧ F t (9*v+2)=e/4 ∧ F t v=9*(e/4)+2)) := by
  obtain ⟨n,c,p,b,k,r,hc,rfl,rfl,hr⟩ := h
  obtain ⟨ha,hb⟩ := L hc k
  refine ⟨by omega,?_⟩
  rw [addF n,addF n,ha,hb]
  rcases G hr with ⟨he,hf⟩|⟨he,hf,hg⟩
  · exact Or.inl ⟨he,hf.symm⟩
  · exact Or.inr ⟨he,hg,hf⟩

theorem turn_step {v t e : ℕ} (h : TurnPass v t e) :
    0<t ∧ ((e%4=2 ∧ F t (9*v+2)=F t v) ∨
      (e%4=0 ∧ F t (9*v+2)=e/4 ∧ F t v=9*(e/4)+2)) :=
  turn_step_of turn_row turn_gate h

end
end Coverage.Direct
