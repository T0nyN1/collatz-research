import Coverage.ElevenCap
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

theorem eleven_short_of (A : type_of% @arc_separation) (B : type_of% @trio_finite)
    {x p q h : ℕ} (hh : 7≤h) (hu : h≤68) (hq : 0<q) (hs : q≤85*10^h)
    (hm : ∀ k<h, 3^(2+13*k)<x) (hd : 0<Sep.delta p q) (hv : 3*(x:ℝ)*Sep.delta p q≤q) :
    False := by
  obtain ⟨ha,hb⟩ := eleven_rate_three h hh
  have hx := hm (h-1) (by omega)
  have hz : 10^27<q := by
    by_contra! he
    have := ring_rate_short A.2 hq he hd hv
    omega
  have ht : (q:ℝ)^2*Sep.delta p q<72000000 := by
    have hw := Nat.pow_le_pow_left hs 3
    have ht' : (q:ℝ)^3 < 3*(x:ℝ) := by exact_mod_cast (show q^3<3*x by omega)
    have hl := mul_le_mul_of_nonneg_left hv (sq_nonneg (q:ℝ))
    have hp : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hl,ht',hp]
  have hb' : q≤10^540 := by
    refine hs.trans ((Nat.mul_le_mul_left 85
      (Nat.pow_le_pow_right (by decide : 0<10) hu)).trans ?_)
    decide +kernel
  exact hz.not_ge (B hd ht hb')

theorem eleven_short {x p q h : ℕ} (hh : 7≤h) (hu : h≤68) (hq : 0<q) (hs : q≤85*10^h)
    (hm : ∀ k<h, 3^(2+13*k)<x) (hd : 0<Sep.delta p q) (hv : 3*(x:ℝ)*Sep.delta p q≤q) :
    False :=
  eleven_short_of arc_separation trio_finite hh hu hq hs hm hd hv

end
end Coverage.Direct
