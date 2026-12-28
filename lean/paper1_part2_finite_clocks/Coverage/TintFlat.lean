import Coverage.TintJump
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

variable {α : Type} {f : ℕ → α} {N : ℕ}

def closeRow (g : ℕ → α) (N i : ℕ) := if i<6*N then g i else g N

theorem close_rim {g : ℕ → α} (h : Aligned g N) (hN : 0<N) :
    Rim (closeRow g N) N := by
  have r : ∀ j, j<6*N → closeRow g N j=g j := fun j hj => ite_eq_left hj
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i hi hu
    rw [r (2*i) (by omega),r i (by omega),r (2*i+1) (by omega)]
    exact h.1 i hi hu
  · intro i hi hu
    rw [r (3*i) (by omega),r i (by omega),r (3*i+1) (by omega),r (3*i+2) (by omega)]
    exact h.2 i hi hu
  · rw [r (3*N) (by omega), (h.2 N le_rfl (by omega)).1]
    exact ite_eq_right (by omega)
  · rw [r (2*N) (by omega), (h.1 N le_rfl (by omega)).1]
    exact ite_eq_right (by omega)

theorem no_switch (J : type_of% @tint_jump) {g : ℕ → α} (h : Rim g N)
    {j : ℕ} (hl : N<j) (hu : j≤2*N) : g (j-1)=g j := by
  have div (a : ℕ) : ∀ i, N < i → i≤2*N → Switch g i → 3^a ∣ i := by
    induction a with
    | zero => simp
    | succ a ih =>
      intro i hi he hs
      obtain ⟨u,h1,h2,h3,h4⟩ := J h hi he hs
      have hu3 : 3^(a+1)∣3*u := by
        rw [pow_succ']
        exact Nat.mul_dvd_mul_left 3 (ih u h1 h2 h3)
      rcases h4 with h4|h4
      · rw [← h4] at hu3
        exact ((show Nat.Coprime 3 2 by decide).pow_left _).dvd_of_dvd_mul_left hu3
      · rw [← h4] at hu3
        exact ((show Nat.Coprime 3 4 by decide).pow_left _).dvd_of_dvd_mul_left hu3
  by_contra he
  have hl3 := Nat.le_of_dvd (show 0<j by omega) (div j j hl hu he)
  exact (Nat.lt_two_pow_self (n:=j)).not_ge
    ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans hl3)

theorem tint_flat_of (J : type_of% @tint_jump) :
    ∀ {α : Type} {N : ℕ} {g : ℕ → α}, Aligned g N → 0<N →
      ∀ j, N≤j → j<6*N → g j=g N := by
  intro α N g h hN
  have low : ∀ j, N≤j → j≤2*N → g j=g N := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hl hu
      rcases Nat.eq_or_lt_of_le hl with he|he
      · rw [he]
      have hs := no_switch J (close_rim h hN) he hu
      simp only [closeRow,Nat.add_sub_cancel,ite_eq_left (show j<6*N by omega),
        ite_eq_left (show j+1<6*N by omega)] at hs
      exact hs.symm.trans (ih (by omega) (by omega))
  intro j hl hu
  by_cases a : j≤2*N
  · exact low j hl a
  by_cases b : j<3*N
  · obtain ⟨h1,h2⟩ := h.1 (j/2) (by omega) (by omega)
    apply Eq.trans _ (low (j/2) (by omega) (by omega))
    rcases Nat.mod_two_eq_zero_or_one j with he|he
    · rw [show 2*(j/2)=j by omega] at h1;exact h1
    · rw [show 2*(j/2)+1=j by omega] at h2;exact h2
  obtain ⟨h1,h2,h3⟩ := h.2 (j/3) (by omega) (by omega)
  apply Eq.trans _ (low (j/3) (by omega) (by omega))
  rcases show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega with he|he|he
  · rw [show 3*(j/3)=j by omega] at h1;exact h1
  · rw [show 3*(j/3)+1=j by omega] at h2;exact h2
  · rw [show 3*(j/3)+2=j by omega] at h3;exact h3

theorem tint_flat {g : ℕ → α} (h : Aligned g N) (hN : 0<N) :
    ∀ j, N≤j → j<6*N → g j=g N :=
  tint_flat_of tint_jump h hN

end
end Coverage.Shade
