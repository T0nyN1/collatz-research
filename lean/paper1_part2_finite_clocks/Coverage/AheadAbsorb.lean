import Coverage.AheadScale
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem ahead_source (hl : 16*v*a*2^l*2^k≤3^k) (hp : 3^k*p≤4^k) :
    64*v*(a*p)^2≤4^k := by
  have h0 := Nat.mul_le_mul_right (2^k) (Nat.le_mul_of_pos_right (16*v*a)
    (by positivity : 0<2^l))
  have h1 := (Nat.mul_le_mul_right p (h0.trans hl)).trans hp
  have hz : 4^k=(2^k)^2 := by rw [←pow_mul,mul_comm,pow_mul];rfl
  rw [hz,pow_two] at h1
  have h2 : 16*v*(a*p)≤2^k := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^k)
    convert h1 using 1
    ring
  have h3 : 64*v≤(16*v)^2 := by
    linarith only [Nat.le_self_pow (by decide : (2:ℕ)≠0) v,Nat.zero_le v]
  rw [hz]
  apply le_trans _ (Nat.pow_le_pow_left h2 2)
  rw [mul_pow (16*v)]
  exact Nat.mul_le_mul_right _ h3

theorem ahead_cost (h : 16*v*a*2^l*2^k≤3^k) :
    (16:ℝ)*v*a*(2^l*(8/3:ℝ)^k)≤4^k := by
  have he : (16:ℝ)*v*a*2^l*2^k≤3^k := by exact_mod_cast h
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity),
    show (8:ℝ)^k=2^k*4^k by rw [←mul_pow];norm_num]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ)≤4^k)]

theorem ahead_absorb_of (A : type_of% @ahead_spill) (S : type_of% @ahead_scale) :
    ∀ {d p k m l : ℕ}, Odd d → 8192≤k → m≤l → 28*l≤k → 3^k*p≤4^k → ∀ x,
    4*(64^m*(3*k+1))*(hits (spilled d x p (k+l)) k)^2 ≤ 4^k := by
  intro d p k m l hd hk hm hl hp x
  have hs := S hk hm hl
  let V := 64^m*(3*k+1)
  have h2 : (64:ℝ)*V*((clockC (k+l):ℝ)*p)^2≤4^k := by
    exact_mod_cast ahead_source hs hp
  exact_mod_cast affine_split (by positivity) (by positivity) (A hd k l x p)
    h2 (ahead_cost hs)

theorem ahead_absorb (hd : Odd d) (hk : 8192≤k) (hm : m≤l) (hl : 28*l≤k)
    (hp : 3^k*p≤4^k) (x : ℕ) :
    4*(64^m*(3*k+1))*(hits (spilled d x p (k+l)) k)^2 ≤ 4^k :=
  ahead_absorb_of ahead_spill ahead_scale hd hk hm hl hp x

end
end Coverage.Shade
