import Coverage.TurnMeet
import Coverage.TurnStart
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

inductive TurnEnd (A : ℕ) : ℕ → Prop where
  | early {r e} : TurnEven A r e → e%4=2 → TurnEnd A (r+2)
  | later {r v t w l e} : TurnEven A r (4*v) → TurnTrace v t w →
      TurnPass w l e → e%4=2 → TurnEnd A (r+2+(t+l))

theorem turn_odd_of (B : type_of% @turn_start) (G : type_of% @turn_gate) (M : type_of% @turn_meet)
    {x z D d A : ℕ} (h : TurnData x z D d A) {t : ℕ} (g : TurnEnd A t) :
    0<(z-5)/2 ∧ (z-5)/2<x ∧
    F (3*D+3+t) z=F (3*D+2+t) ((z-5)/2) := by
  obtain ⟨ha,hb,hz,hc⟩ := B h
  refine ⟨ha,hb,?_⟩
  rw [addF (3*D+3),addF (3*D+2),hz,hc]
  cases g with
  | early hr he =>
    exact ((G hr).resolve_right (by intro hi;have := hi.1;omega)).2
  | later hr trace s he =>
    obtain ⟨_,h₁,h₂⟩ := (G hr).resolve_left (by intro hi;have := hi.1;omega)
    rw [Nat.mul_div_cancel_left _ (by decide : 0<4)] at h₁ h₂
    conv_lhs => rw [addF,h₁]
    conv_rhs => rw [addF,h₂]
    exact M trace s he

theorem turn_odd {x z D d A : ℕ} (h : TurnData x z D d A) {t : ℕ} (g : TurnEnd A t) :
    0<(z-5)/2 ∧ (z-5)/2<x ∧
    F (3*D+3+t) z=F (3*D+2+t) ((z-5)/2) :=
  turn_odd_of turn_start turn_gate turn_meet h g

end
end Coverage.Direct
