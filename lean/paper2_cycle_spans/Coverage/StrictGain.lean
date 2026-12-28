import Coverage.After
namespace Coverage.Mark
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Ray Pay Real
noncomputable section

theorem odd_power (x n : ℕ) (ho : ∀ i<n, F i x%2=1) : 2^n ∣ x+1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hv : x%2=1 := ho 0 (by omega)
    have he : 3*(x+1)=2*(T x+1) := by unfold T;split <;>omega
    have hp : 2^n ∣ T x+1 := ih (T x) (by
      intro i hi
      have := ho (1+i) (by omega)
      rw [addF] at this
      exact this)
    apply ((by decide : Nat.Coprime 2 3).pow_left (n+1)).dvd_of_dvd_mul_left
    rw [he,pow_succ']
    exact Nat.mul_dvd_mul_left 2 hp

theorem even_exists (x : ℕ) : ∃ i, F i x%2=0 := by
  by_contra! hn
  have hh := odd_power x (x+1) (by intro i _;have := hn i;omega)
  exact (Nat.lt_two_pow_self).not_ge (Nat.le_of_dvd (by omega) hh)

theorem neg_bound (A : type_of% @mark_step) (x : ℕ) {p : ℝ}
    (hl : -3≤p) (hu : p≤0) {t : ℕ} (h : p≤lift t x (-3)) (j : ℕ) :
    p≤lift (t+j) x (-3) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [←Nat.add_assoc,A]
    split <;> linarith

theorem strict_gain_of (A : type_of% @mark_step) :
    ∀ {x : ℕ}, 0<x → ∃ t, gain t x*(x+1)<F t x := by
  intro x hp
  obtain ⟨i,hi⟩ := even_exists x
  have hl : (-3:ℝ)≤lift i x (-3) :=
    neg_bound A x le_rfl (by norm_num) (t:=0) (by simp) i |>.trans (by simp)
  have hv : (-3:ℝ)/2 ≤ lift (i+1) x (-3) := by
    rw [A,ite_eq_left hi];linarith
  have hw : (-3:ℝ)/4 ≤ lift (i+1+1) x (-3) := by
    rw [A];split <;> linarith
  obtain ⟨j,hj⟩ := some_odd (F (i+1+1) x) (posF hp _)
  have hm : F (i+1+1+j) x%2=1 := by rw [addF];exact hj
  have hs := neg_bound A x (by norm_num) (by norm_num) hw j
  have hh : 0<lift (i+1+1+j+1) x (-3) := by
    rw [A,ite_eq_right (by omega)];linarith only [hs]
  refine ⟨i+1+1+j+1,?_⟩
  rw [lift] at hh
  linarith only [hh]

theorem strict_gain {x : ℕ} (hp : 0<x) : ∃ t, gain t x*(x+1)<F t x :=
  strict_gain_of mark_step hp


end
end Coverage.Mark
