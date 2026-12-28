import Coverage.TurnOdd
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

structure TurnRoll (m D u A : ℕ) : Prop where
  high : 1≤D
  rise : m+1=8^D*u
  land : 3*(9^D*u)=4*A+5

theorem TurnRoll.floor {m D u A : ℕ} (h : TurnRoll m D u A) : 7≤m := by
  have hu : 0<u := by
    by_contra! he
    have hh := h.rise
    rw [show u=0 by omega,mul_zero] at hh;omega
  have hi : 8≤8^D := Nat.pow_le_pow_right (by decide : 0<8) h.high
  have ht := Nat.mul_le_mul hi hu
  have := h.rise
  omega

theorem TurnRoll.data {x m D u A : ℕ} (h : TurnRoll m D u A)
    (hl : 3*m≤x) : TurnData x (6*m+1) D (3*u) A := by
  have := h.floor
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [←mul_assoc 2 3 u,mul_left_comm (8^D),←h.rise];omega
  · rw [mul_left_comm,h.land]

theorem turn_origin_of (O : type_of% @turn_odd)
    {x m D u A : ℕ} (h : TurnRoll m D u A)
    (hl : 3*m≤x) (hg : RollHit x (9*m+2)) {t : ℕ} (g : TurnEnd A t) :
    0<3*m-2 ∧ 3*m-2<x ∧ RollHit x (3*m-2) := by
  obtain ⟨ha,hb,he⟩ := O (h.data hl) g
  have hs := h.floor
  rw [show (6*m+1-5)/2=3*m-2 by omega] at he
  have hi : F 1 (6*m+1)=9*m+2 := by
    change T (6*m+1)=_
    unfold T;split_ifs <;> omega
  have hj : RollHit x (6*m+1) := hg.trans ⟨0,1,hi.symm⟩
  exact ⟨by omega,by omega,hj.trans ⟨_,_,he⟩⟩

theorem turn_origin {x m D u A : ℕ} (h : TurnRoll m D u A)
    (hl : 3*m≤x) (hg : RollHit x (9*m+2)) {t : ℕ} (g : TurnEnd A t) :
    0<3*m-2 ∧ 3*m-2<x ∧ RollHit x (3*m-2) :=
  turn_origin_of turn_odd h hl hg g

end
end Coverage.Direct
