import Coverage.FourthDigits
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct

def beside (y a : ℕ → ℤ) (r u z : ℕ) : Prop :=
  a r=(z:ℤ)+1 ∧ y r=a r*(2*u+1:ℤ)

theorem next_half {p q r u z : ℕ} {y a : ℕ → ℤ}
    (b : Board p q y a) (hr : r<q) (h : beside y a r u z) :
    let d := if p ≤ q+r then 1 else 2
    let s := arcJump p q r
    (d ≤ z+1 ∧ ∃ v : ℕ, 2*v=3*u+1 ∧ beside y a s v (z+1-d)) ∨
    (z+1 ≤ d ∧ ∃ v : ℕ, 4*v=3*u ∧ beside y a s v (z+2-d)) := by
  set s := arcJump p q r
  have hs := arc_lt b.band hr
  have ha := b.data.low r hr
  have hb := b.data.low s hs
  have ht := b.data.rule r hr
  have hc := b.data.parity s hs
  have hp := b.data.pos s hs
  obtain ⟨hz,hy⟩ := h
  obtain ⟨v,hv⟩ : ∃ v : ℕ, y s=a s*(2*v+1:ℤ) := by
    rcases show a s=1 ∨ a s=2 by omega with e|e
    · refine ⟨(y s/2).toNat,?_⟩
      rw [e,one_mul]; omega
    refine ⟨(y s/4).toNat,?_⟩
    rw [e];omega
  rw [hy] at ht
  change arcFac p q r*y s=_ at ht
  rw [hv] at ht
  unfold arcFac at ht
  by_cases he : p ≤ q+r
  · have hu := col_up b hr he
    change a r ≤ a s at hu
    rw [ite_eq_left he] at ht
    simp only [ite_eq_left he]
    rcases show a s=a r ∨ (a r=1 ∧ a s=2) by omega with hh|⟨h₁,h₂⟩
    · refine Or.inl ⟨by omega,v,?_,by omega,hv⟩
      rw [hh] at ht
      rcases show a r=1 ∨ a r=2 by omega with h₁|h₁ <;> rw [h₁] at ht <;> omega
    refine Or.inr ⟨by omega,v,?_,by omega,hv⟩
    rw [h₁,h₂] at ht;omega
  have hu := b.down r hr (by omega)
  change a s ≤ a r at hu
  rw [ite_eq_right he] at ht
  simp only [ite_eq_right he]
  rcases show a s=a r ∨ (a r=2 ∧ a s=1) by omega with hh|⟨h₁,h₂⟩
  · refine Or.inr ⟨by omega,v,?_,by omega,hv⟩
    rw [hh] at ht
    rcases show a r=1 ∨ a r=2 by omega with h₁|h₁ <;> rw [h₁] at ht <;> omega
  refine Or.inl ⟨by omega,v,?_,by omega,hv⟩
  rw [h₁,h₂] at ht;omega

end Coverage.CoprimeAttack.Fourth

