import Coverage.TintDigits
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

variable {α : Type} {f : ℕ → α} {N : ℕ}

def Rim (g : ℕ → α) (N : ℕ) :=
  Aligned g N ∧ g (6*N)=g (3*N) ∧ g (6*N)=g (2*N)

def Switch (g : ℕ → α) (j : ℕ) := g (j-1)≠g j

theorem double_switch {g : ℕ → α} (h : Rim g N) {j : ℕ}
    (hl : N<j) (hu : j≤3*N) (hs : Switch g j) : Switch g (2*j) := by
  intro e
  have h1 := (h.1.1 (j-1) (by omega) (by omega)).2
  rw [show 2*(j-1)+1=2*j-1 by omega] at h1
  have h2 : g (2*j)=g j := by
    by_cases hj : j<3*N
    · exact (h.1.1 _ hl.le hj).1
    have : j=3*N := by omega
    subst j
    rw [show 2*(3*N)=6*N by omega,h.2.1]
  exact hs (h1.symm.trans (e.trans h2))

theorem third_switch {g : ℕ → α} (h : Rim g N) {j : ℕ}
    (hl : 3*N<j) (hu : j≤6*N) (hs : Switch g j) :
    ∃ u, N<u ∧ u≤2*N ∧ Switch g u ∧ j=3*u := by
  by_cases hj : j%3=0
  · refine ⟨j/3,by omega,by omega,?_,by omega⟩
    intro e
    have h1 := (h.1.2 (j/3-1) (by omega) (by omega)).2.2
    rw [show 3*(j/3-1)+2=j-1 by omega] at h1
    have h2 : g j=g (j/3) := by
      by_cases hlt : j<6*N
      · have he := (h.1.2 (j/3) (by omega) (by omega)).1
        rw [show 3*(j/3)=j by omega] at he
        exact he
      rw [show j/3=2*N by omega,show j=6*N by omega]
      exact h.2.2
    exact hs (h1.trans (e.trans h2.symm))
  obtain ⟨a,b,c⟩ := h.1.2 (j/3) (by omega) (by omega)
  exfalso
  apply hs
  rcases show j%3=1 ∨ j%3=2 by omega with hr|hr
  · rw [show 3*(j/3)=j-1 by omega] at a
    rw [show 3*(j/3)+1=j by omega] at b
    exact a.trans b.symm
  · rw [show 3*(j/3)+1=j-1 by omega] at b
    rw [show 3*(j/3)+2=j by omega] at c
    exact b.trans c.symm

theorem tint_jump {g : ℕ → α} (h : Rim g N) {j : ℕ}
    (hl : N<j) (hu : j≤2*N) (hs : Switch g j) :
    ∃ u, N<u ∧ u≤2*N ∧ Switch g u ∧ (2*j=3*u ∨ 4*j=3*u) := by
  have d := double_switch h hl (by omega) hs
  by_cases hj : 3*N<2*j
  · obtain ⟨u,h1,h2,h3,h4⟩ := third_switch h hj (by omega) d
    exact ⟨u,h1,h2,h3,Or.inl h4⟩
  have d2 := double_switch h (by omega) (by omega) d
  obtain ⟨u,h1,h2,h3,h4⟩ := third_switch h (by omega) (by omega) d2
  exact ⟨u,h1,h2,h3,Or.inr (by omega)⟩

end
end Coverage.Shade
