import Coverage.LiftCheap
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Coverage.RayAttack.Large.Half

theorem lift_grow {x N : ℕ} {y e : ℕ → ℕ} (H : LiftRules x N y e) {j : ℕ} (hj : j<N) :
    2*y (j+1)≤3*y j+1 := by
  have := Nat.mul_le_mul_right (y (j+1)) (Nat.pow_le_pow_right (by decide : 0<2) (H.step j hj).1)
  rw [(H.step j hj).2] at this
  exact this

theorem lift_thin {x N : ℕ} {y e : ℕ → ℕ} (H : LiftRules x N y e) {j : ℕ} (hj : j<N)
    (hg : 3*y j+1<4*y (j+1)) :
    e j=1 ∧ 2*y (j+1)=3*y j+1 := by
  have he := H.step j hj
  have hp : e j=1 := by
    by_contra! hh
    have hv := Nat.mul_le_mul_right (y (j+1))
      (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤e j by omega))
    rw [he.2] at hv
    exact hg.not_ge hv
  exact ⟨hp,by rw [hp] at he;exact he.2⟩

theorem lift_three {x N : ℕ} {y e : ℕ → ℕ} (H : LiftRules x N y e) (h0 : y 0=x)
    {j : ℕ} (hj : j<N) (he : e j=3) : 3≤j := by
  have h := H.high j hj he
  by_contra! hf
  have hx := H.hx
  interval_cases j
  · omega
  · have h₀ : 2*y 1≤3*y 0+1 := lift_grow H (show 0<N by omega)
    omega
  have h₀ : 2*y 1≤3*y 0+1 := lift_grow H (show 0<N by omega)
  have h₁ : 2*y 2≤3*y 1+1 := lift_grow H (show 1<N by omega)
  omega

set_option maxHeartbeats 500000 in
private theorem lift_past_calc {t u v w z : ℕ} (h0 : 2*u=3*t+1) (h1 : 4*v=3*u+1)
    (h2 : 2*w=3*v+1) (h3 : 8*z=3*w+1) (ho : z%2=1) :
    ∃ r, t=256*r+187 ∧ u=384*r+281 ∧ v=288*r+211 ∧ w=432*r+317 ∧ z=162*r+119 := by
  have hm : 81*t+85=128*z := by linarith
  have hp : z=2*(z/2)+1 := by omega
  have ha : t+256*(56*t)=256*(177*(z/2)+29)+187 := by linarith
  have hk : 56*t≤177*(z/2)+29 := by linarith only [ha,Nat.zero_le t]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hk
  have ht : t=256*r+187 := by linarith
  exact ⟨r,ht,by linarith,by linarith,by linarith,by linarith⟩

theorem lift_past_of (C : type_of% @lift_cheap)
    {x N : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (h : ¬LiftVisit x N y)
    {i : ℕ} (hi : i+3<N) (he : e (i+3)=3) :
    e i=1 ∧ e (i+1)=2 ∧ e (i+2)=1 ∧
    ∃ u, y i=256*u+187 ∧ y (i+1)=384*u+281 ∧
         y (i+2)=288*u+211 ∧ y (i+3)=432*u+317 ∧ y (i+4)=162*u+119 := by
  have R := C H h
  have hx := H.hx
  have h3 := R.high _ hi he
  have h4 := (H.step _ hi).2
  rw [he] at h4
  norm_num at h4
  have ho := (H.band (i+4) hi).2.2
  have hu := (H.band i (by omega)).2.1
  have hv := (H.band (i+1) (by omega)).2.1
  have hw := (H.band (i+2) (by omega)).2.1
  have h2 : e (i+2)=1 ∧ 2*y (i+3)=3*y (i+2)+1 :=
    lift_thin R (show i+2<N by omega) (show 3*y (i+2)+1<4*y (i+3) by linarith)
  have h1 : e (i+1)=2 ∧ 4*y (i+2)=3*y (i+1)+1 := by
    rcases lift_step R (show i+1<N by omega) with a|a|a
    · exact (R.strike (i+1) hi a.1 h2.1 he).elim
    · exact a
    have hh : 8*y (i+2)=3*y (i+1)+1 := a.2.1
    linarith only [hh,h2.2,h3,hv,hx]
  have h0 : e i=1 ∧ 2*y (i+1)=3*y i+1 :=
    lift_thin R (show i<N by omega)
      (by linarith only [h1.2,h2.2,h3,hu,hx])
  exact ⟨h0.1,h1.1,h2.1,lift_past_calc h0.2 h1.2 h2.2 h4 ho⟩

theorem lift_past {x N : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (h : ¬LiftVisit x N y)
    {i : ℕ} (hi : i+3<N) (he : e (i+3)=3) :
    e i=1 ∧ e (i+1)=2 ∧ e (i+2)=1 ∧
    ∃ u, y i=256*u+187 ∧ y (i+1)=384*u+281 ∧
         y (i+2)=288*u+211 ∧ y (i+3)=432*u+317 ∧ y (i+4)=162*u+119 :=
  lift_past_of lift_cheap H h hi he
end
end Coverage.Direct
