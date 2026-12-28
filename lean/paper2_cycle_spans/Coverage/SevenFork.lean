import Coverage.SevenUpper
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem seven_block {x m y : ℕ} (b : RollBase x m) (ht : RollHit x y)
    (hs : SpurAt (3*m) y) : False := by
  obtain ⟨a,hp,hl,k,hg⟩ := hs
  exact hl.not_ge (b.floor hp (ht.trans ⟨0,k,hg.symm⟩))

theorem seven_fork_of (H : type_of% @seven_half) (U : type_of% @seven_upper) (G : type_of% @peak_gate)
    {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    2≤D ∧ RollHit x (3^(q+1)*j-1) := by
  have h₁ := b.hit.trans (H h)
  have h₂ : 1<3^(q+1)*j := by
    have hj : 0<j := by have := h.odd;omega
    rw [pow_succ',mul_assoc]
    have : 0<3^q*j := by positivity
    omega
  have hd : 2≤D := by
    by_contra! hd
    have hk := b.floor (by omega) h₁
    have hr := h.rise
    have hl := h.land
    have := h.pos
    have hf : D=1 := by have := h.steps;omega
    rw [hf] at hr hl
    rw [mul_assoc 2] at hl
    rw [pow_succ',mul_assoc] at hk
    have := Nat.mul_le_mul_right j (Nat.pow_le_pow_left (by decide : 3≤4) q)
    omega
  have ho := h.parity (q+1)
  refine ⟨hd,?_⟩
  obtain ⟨s,_,he|he⟩ := G h₂ (by omega)
  · exact (seven_block b (h₁.trans ⟨s,s,he⟩) (U h hd)).elim
  · exact h₁.trans ⟨s,s,he⟩

theorem seven_fork {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    2≤D ∧ RollHit x (3^(q+1)*j-1) :=
  seven_fork_of seven_half seven_upper peak_gate b h

end
end Coverage.Direct
