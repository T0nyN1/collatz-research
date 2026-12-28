import Coverage.TurnChange
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def TurnPair (w k y z : ℕ) : Prop :=
  (y=F k (9*w+2) ∧ z=F k w) ∨ (y=F k w ∧ z=F k (9*w+2))

def TurnLink (v t w : ℕ) : Prop :=
  ∀ k, 0<k → TurnPair w k (F (t+k) (9*v+2)) (F (t+k) v)

theorem TurnLink.thenLink {v t w s u : ℕ} (p : TurnLink v t w) (q : TurnLink w s u) :
    TurnLink v (t+s) u := by
  intro k hk
  rw [add_assoc]
  have hi := p (s+k) (by omega)
  have hj := q k hk
  rcases hi with ⟨he,hf⟩|⟨he,hf⟩ <;> rw [he,hf]
  · exact hj
  rcases hj with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inr ⟨h₂,h₁⟩
  · exact Or.inl ⟨h₂,h₁⟩

inductive TurnTrace : ℕ → ℕ → ℕ → Prop where
  | nil (v : ℕ) : TurnTrace v 0 v
  | flip {v t w l u} : TurnTrace v t w → TurnPass w l (4*u) → TurnTrace v (t+l) u
  | extra {v t w l u} : TurnTrace v t w → 0<l → TurnLink w l u → TurnTrace v (t+l) u

theorem turn_path_of (S : type_of% @turn_step)
    {v t w : ℕ} (h : TurnTrace v t w) :
    TurnLink v t w := by
  induction h with
  | nil => exact fun k _ => by rw [zero_add];exact Or.inl ⟨rfl,rfl⟩
  | flip h r ih =>
    obtain ⟨hp,hd⟩ := S r
    rcases hd with ⟨he,_⟩|⟨he,h₁,h₂⟩
    · omega
    rw [Nat.mul_div_cancel_left _ (by decide : 0<4)] at h₁ h₂
    apply ih.thenLink
    intro k _
    rw [addF,addF,h₁,h₂]
    exact Or.inr ⟨rfl,rfl⟩
  | extra h _ r ih => exact ih.thenLink r

theorem turn_path {v t w : ℕ} (h : TurnTrace v t w) :
    TurnLink v t w :=
  turn_path_of turn_step h

end
end Coverage.Direct
