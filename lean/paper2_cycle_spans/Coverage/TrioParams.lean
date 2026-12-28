import Coverage.SidLarge

namespace Coverage.RayAttack.Large
set_option autoImplicit false
noncomputable section

section Weights

def P : ℝ := 8/3
def B : ℝ := 27/5
def G : ℝ := 320/243
def I : ℝ := 19683/12800
def R : ℝ := 53/4

theorem split (u v : ℕ) : P^u*B^v=G^(2*u+3*v)*I^(u+2*v) := by
  have hp : P=G^2*I := by norm_num [P,G,I]
  have hb : B=G^3*I^2 := by norm_num [B,G,I]
  rw [hp,hb,mul_pow,mul_pow,pow_add,pow_add,pow_mul,pow_mul G,pow_mul I]
  ring

/-- Two nonnegative exponent comparisons avoid negative powers. -/
theorem exponents {n t s u v D : ℕ} (hn : 251≤n)
    (ht : t=661*n/50+8) (hs : s=93*n/50) (hu : u+s+2*v=D)
    (hv : 2*D≤v+t+1) (hd : 80*D≤47*t) :
    (2*u+3*v)*25 ≤ 2*(32*n+75)+3*(58*n) ∧
    (u+2*v)*25 ≤ 32*n+75+2*(58*n) := by
  have h₁ : 50*t≤661*n+400 := by omega
  have h₂ : 93*n≤50*s+50 := by omega
  constructor <;> omega

theorem envelope {n t s u v D : ℕ} (hn : 251≤n)
    (ht : t=661*n/50+8) (hs : s=93*n/50) (hu : u+s+2*v=D)
    (hv : 2*D≤v+t+1) (hd : 80*D≤47*t) :
    P^u*B^v ≤ 19*(R^n)^2 := by
  obtain ⟨ha,hb⟩ := exponents hn ht hs hu hv hd
  have hg : 1≤G := by norm_num [G]
  have hi : 1≤I := by norm_num [I]
  have hg' : 0<G := lt_of_lt_of_le (by norm_num) hg
  have hi' : 0<I := lt_of_lt_of_le (by norm_num) hi
  have hr : 0<R := by norm_num [R]
  have hp : 0<P := by norm_num [P]
  have hq : 0<B := by norm_num [B]
  have h₁ : P^3≤19 := by norm_num [P]
  have h₂ : P^32*B^58≤R^50 := by norm_num [P,B,R]
  apply le_of_pow_le_pow_left₀ (by decide : 25≠0) (by positivity)
  calc
    (P^u*B^v)^25 ≤ P^(32*n+75)*B^(58*n) := by
      rw [split,split (32*n+75),mul_pow,←pow_mul,←pow_mul]
      exact mul_le_mul (pow_le_pow_right₀ hg ha) (pow_le_pow_right₀ hi hb)
        (by positivity) (by positivity)
    _ = (P^3)^25*(P^32*B^58)^n := by
      rw [pow_add,pow_mul,pow_mul B,mul_pow,←pow_mul P 3]
      ring
    _ ≤ (19:ℝ)^25*(R^50)^n :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) (pow_le_pow_left₀ (by positivity) h₂ _)
        (by positivity) (by positivity)
    _ = (19*(R^n)^2)^25 := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,show 50*n=n*(2*25) by omega]

theorem tail {n s : ℕ} (hs : s=93*n/50) : (4:ℝ)^s≤R^n := by
  have hr : 0<R := by norm_num [R]
  have h₀ : (4:ℝ)^93≤R^50 := by norm_num [R]
  apply le_of_pow_le_pow_left₀ (by decide : 50≠0) (by positivity)
  rw [←pow_mul,←pow_mul,Nat.mul_comm n 50,pow_mul R]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) (by omega : s*50≤93*n)).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h₀ _)

theorem impossible {m r z f : ℝ} (hr : 0<r) (hm : 10*r<m)
    (hz : z≤r) (hf : f≤19*r^2)
    (he : m^4 ≤ (4*m^2+4*m*z)*f) (hz' : 0≤z) : False := by
  have hp : 0<m := by linarith
  have hl : 4*m^2+4*m*z≤5*m^2 := by
    have ht := mul_le_mul_of_nonneg_left (show 4*z≤m by linarith) hp.le
    linarith only [ht]
  have hu : (10*r)^2<m^2 := pow_lt_pow_left₀ hm (by positivity) (by decide)
  have h : m^4 < m^4 :=
    calc
      _ ≤ (4*m^2+4*m*z)*(19*r^2) := he.trans (mul_le_mul_of_nonneg_left hf (by positivity))
      _ ≤ 5*m^2*(19*r^2) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ < m^2*m^2 := by
        have hv : 95*r^2<m^2 := by linarith only [hu,sq_nonneg r]
        linarith only [mul_lt_mul_of_pos_left hv (by positivity : 0<m^2)]
      _ = _ := by ring
  exact lt_irrefl _ h

end Weights



theorem trio_params_ten {n t s u v D M : ℕ} (hn : 251≤n) (ht : t=661*n/50+8)
    (hs : s=93*n/50) (hm : 10*53^n<M*4^n)
    (hu : u+s+2*v=D) (hv : 2*D≤v+t+1) (hd : 80*D≤47*t)
    (he : M^4*3^u*5^v ≤ (4*M^2+4*M*4^s)*8^u*27^v) : False := by
  have hr : 0<R := by norm_num [R]
  have hm' : 10*R^n < (M:ℝ) := by
    rw [R,div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity)]
    exact_mod_cast hm
  have he' : (M:ℝ)^4 ≤ (4*(M:ℝ)^2+4*M*4^s)*(P^u*B^v) := by
    rw [P,B,div_pow,div_pow,←mul_div_mul_comm,←mul_div_assoc,
        le_div_iff₀ (by positivity),←mul_assoc,←mul_assoc]
    exact_mod_cast he
  exact impossible (by positivity) hm' (tail hs) (envelope hn ht hs hu hv hd) he' (by positivity)

theorem trio_params {n t s u v D M : ℕ} (hn : 251≤n) (ht : t=661*n/50+8)
    (hs : s=93*n/50) (hm : 64*53^n<M*4^n)
    (hu : u+s+2*v=D) (hv : 2*D≤v+t+1) (hd : 80*D≤47*t)
    (he : M^4*3^u*5^v ≤ (4*M^2+4*M*4^s)*8^u*27^v) : False := by
  exact trio_params_ten hn ht hs
    ((Nat.mul_le_mul_right _ (by decide : 10≤64)).trans_lt hm) hu hv hd he

end
end Coverage.RayAttack.Large
