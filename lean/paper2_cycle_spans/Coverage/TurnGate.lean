import Coverage.TrioRollOne
import Coverage.SevenRun
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def TurnEven (A r e : ℕ) : Prop :=
  ∃ d, d%2=1 ∧ A+1=2^r*d ∧ e+1=3^r*d

theorem turn_gate_of (R : type_of% @roll_one_down)
    {A r e : ℕ} (h : TurnEven A r e) :
    (e%4=2 ∧ F (r+2) (3*A+2)=F (r+2) A) ∨
    (e%4=0 ∧ F (r+2) (3*A+2)=9*(e/4)+2 ∧ F (r+2) A=e/4) := by
  obtain ⟨d,hd,ha,he⟩ := h
  have hi : F r A=e := by have := (Guard.climb ha).1;omega
  have hc : 3*A+2+1=2^r*(3*d) := by rw [mul_left_comm,←ha];omega
  have ht : F r (3*A+2)=3*e+2 := by
    have hg := (Guard.climb hc).1
    rw [mul_left_comm,←he] at hg
    omega
  have ho : 3^r*d%2=1 := by
    clear ha he hi hc ht
    induction r with
    | zero => simpa using hd
    | succ r ih => rw [pow_succ',mul_assoc];omega
  rw [addF r,addF r,hi,ht]
  rcases (R (show e%2=0 by omega)).2 with h₁|h₂
  · obtain ⟨h₁,h₂,h₃⟩ := h₁
    right;exact ⟨h₁,by omega,by omega⟩
  · exact Or.inl ⟨h₂.1,h₂.2.2⟩

theorem turn_gate {A r e : ℕ} (h : TurnEven A r e) :
    (e%4=2 ∧ F (r+2) (3*A+2)=F (r+2) A) ∨
    (e%4=0 ∧ F (r+2) (3*A+2)=9*(e/4)+2 ∧ F (r+2) A=e/4) :=
  turn_gate_of roll_one_down h

end
end Coverage.Direct
