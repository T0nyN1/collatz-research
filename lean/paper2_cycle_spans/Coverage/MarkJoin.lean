import Coverage.MarkStep
namespace Coverage.Mark
open Collatz InverseBudget InverseOpt FirstMerge Ray
noncomputable section

def Shift (x : ℕ) (v : ℝ) (a : ℕ) (w : ℝ) (k d : ℤ) :=
  ∃ t s, Meet x v t a w s ∧ (odds t x:ℤ) - odds s a=k ∧ (t:ℤ)-s=d

def Maximal (x : ℕ) (v : ℝ) :=
  ∀ a w k d, Tag a w → Shift x v a w k d → k<0 ∨ k=0 ∧ d≤0

def Bounded (x : ℕ) (v : ℝ) :=
  ∃ b : ℤ, ∀ a w k d, Tag a w → Shift x v a w k d → k≤b ∧ d≤b

variable {x a y t s : ℕ} {v w u : ℝ} {k d l e : ℤ}

theorem Meet.extend (h : Meet x v t a w s) (i : ℕ) : Meet x v (t+i) a w (s+i) := by
  constructor
  · rw [addF,addF s,h.1]
  rw [lift_join,lift_join s,h.1,h.2]

theorem Meet.diff (h : Meet x v t a w s) (i : ℕ) :
    (odds (t+i) x:ℤ) - odds (s+i) a = (odds t x:ℤ) - odds s a := by
  have he : orbit T t x=orbit T s a := h.1
  rw [odds_join,odds_join s,he]
  omega

theorem Shift.id (x : ℕ) (v : ℝ) : Shift x v x v 0 0 :=
  ⟨0,0,⟨rfl,rfl⟩,sub_self _,sub_self _⟩

theorem Shift.flip (h : Shift x v a w k d) : Shift a w x v (-k) (-d) := by
  obtain ⟨t,s,h1,h2,h3⟩ := h
  exact ⟨s,t,⟨h1.1.symm,h1.2.symm⟩,by omega,by omega⟩

theorem mark_join (h : Shift x v a w k d) (g : Shift a w y u l e) :
    Shift x v y u (k+l) (d+e) := by
  obtain ⟨t,s,h1,h2,h3⟩ := h
  obtain ⟨p,q,g1,g2,g3⟩ := g
  have h4 := h1.extend p
  have g4 := g1.extend s
  have h5 := h1.diff p
  have g5 := g1.diff s
  rw [Nat.add_comm p s] at g4 g5
  exact ⟨t+p,q+s,⟨h4.1.trans g4.1,h4.2.trans g4.2⟩,by omega,by omega⟩

end
end Coverage.Mark
