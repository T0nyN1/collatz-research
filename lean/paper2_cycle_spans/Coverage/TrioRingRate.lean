import Coverage.ArcLimit
import Coverage.ArcTurn
import Coverage.ValeSeparation
namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section
open Coverage.Shade Real

theorem ring_rate_floor_of (Arg0 : type_of% @arc_separation) (Arg1 : type_of% @vale_separation) {p q : ℕ}
    (hq : 306≤q) (hp : 1584*q<1000*p) (hr : 1000*p<1586*q) (hl : 0<Sep.delta p q) :
    320<(q:ℝ)^5*Sep.delta p q := by
  by_contra! he
  have h₁ : (q:ℝ)^5*Sep.delta p q≤((320:ℕ):ℝ) := by simpa using he
  have h₂ := arc_barrier Arg0.1 (by omega : 0<q) hq
    (by decide : 200000000*320<306^5) hl h₁
  have h₃ := arc_barrier Arg0.2 (by omega : 0<q) h₂.le
    (by decide : 2*10^28*320<(2^25)^5) hl h₁
  exact he.not_gt (Arg1 (by omega) (by omega) hl.le h₃)

theorem ring_rate_floor {p q : ℕ}
    (hq : 306≤q) (hp : 1584*q<1000*p) (hr : 1000*p<1586*q) (hl : 0<Sep.delta p q) :
    320<(q:ℝ)^5*Sep.delta p q :=
  ring_rate_floor_of arc_separation vale_separation hq hp hr hl

theorem ring_rate_cost {x n : ℕ} (hx : 196608≤x) (p : ℕ)
    (hn : ∀ t<p, F t n%2=1 → x≤F t n) :
    (x:ℝ)*Coverage.Pay.harmonic p n≤odds p n := by
  unfold Coverage.Pay.harmonic
  induction p with
  | zero => simp [odds]
  | succ i ih =>
    have h₂ : (x:ℝ)*Coverage.Pay.rate (orbit T i n)≤((orbit T i n%2:ℕ):ℝ) := by
      rcases Nat.mod_two_eq_zero_or_one (orbit T i n) with he|he
      · simp [Coverage.Pay.rate,he]
      simp only [Coverage.Pay.rate,he,one_ne_zero,ite_false,Nat.cast_one]
      have hx' : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
      have h₁ : (x:ℝ)≤orbit T i n := by
        exact_mod_cast (show x≤orbit T i n from hn i (by omega) he)
      rw [←mul_div_assoc,div_le_iff₀ (hx'.trans_le h₁)]
      linarith
    rw [Finset.sum_range_succ,odds,Nat.cast_add]
    have hi := ih (fun t ht => hn t (by omega))
    linarith only [hi,h₂]

theorem ring_rate_delta_of (Arg0 : type_of% @arc_floor) (Arg1 : type_of% @ring_rate_floor) {x n p q : ℕ} (hx : 196608≤x) (hn : 0<n) (hp : 0<p)
    (hband : ∀ t<p, F t n%2=1 → x≤F t n) (hpos : 0<q)
    (he : F p n=n) (hc : odds p n=q) :
    306≤q ∧ 0<Sep.delta p q ∧ 3*(x:ℝ)*Sep.delta p q≤q ∧ 960*x<q^6 := by
  have hl := arc_positive hn hp he
  rw [hc] at hl
  have hk := ring_rate_cost hx p hband
  have hh := Coverage.Pay.path_log hn p
  change orbit T p n=n at he
  rw [he,hc] at hh
  rw [hc] at hk
  have hv : 3*(x:ℝ)*Sep.delta p q≤q := by
    unfold Sep.delta
    linarith only [hk,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) x)]
  have hx₀ : (196608:ℝ)≤x := by exact_mod_cast hx
  have hh₀ : 589824*Sep.delta p q ≤ q := by
    linarith only [hv,mul_le_mul_of_nonneg_right hx₀ hl.le]
  obtain ⟨hq,h₁,h₂⟩ := Arg0 hpos hl hh₀
  have hw := Arg1 hq h₁ h₂ hl
  refine ⟨hq,hl,hv,?_⟩
  have hx' : (0:ℝ)<x := by linarith only [hx₀]
  have hg : 960*(x:ℝ)<(q:ℝ)^6 := by
    linarith only [mul_lt_mul_of_pos_left hw hx',
      mul_le_mul_of_nonneg_left hv (show (0:ℝ)≤(q:ℝ)^5 by positivity)]
  exact_mod_cast hg

theorem ring_rate_delta {x n p q : ℕ} (hx : 196608≤x) (hn : 0<n) (hp : 0<p)
    (hband : ∀ t<p, F t n%2=1 → x≤F t n) (hpos : 0<q)
    (he : F p n=n) (hc : odds p n=q) :
    306≤q ∧ 0<Sep.delta p q ∧ 3*(x:ℝ)*Sep.delta p q≤q ∧ 960*x<q^6 :=
  ring_rate_delta_of arc_floor ring_rate_floor hx hn hp hband hpos he hc

theorem ring_rate_short {p q x C k : ℕ} (h : FarSlope k C) (hp : 0<q) (hq : q≤k)
    (hl : 0<Sep.delta p q) (hv : 3*(x:ℝ)*Sep.delta p q≤q) : 3*x≤C*q := by
  have hu := h p q hp hq
  rw [abs_of_pos hl] at hu
  have hw : 3*(x:ℝ)≤C*q := by
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) x),
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) C)]
  exact_mod_cast hw

theorem ring_rate_pow {h : ℕ} (hh : 9≤h) :
    (17*6^h)^6≤960*3^(4+12*(h-1)) := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [pow_succ 6 h,←mul_assoc 17,mul_pow,
      show 4+12*(h+1-1)=4+12*(h-1)+12 by omega,pow_add 3 _ 12,←mul_assoc 960]
    exact Nat.mul_le_mul ih (by decide)

theorem ring_rate_stop_of (Arg0 : type_of% @ring_rate_delta) (Arg1 : type_of% @affine_bound) (Arg2 : type_of% @arc_separation) {x n p q h : ℕ} (hx : 196608≤x) (hn : 0<n) (hp : 0<p)
    (hband : ∀ t<p, F t n%2=1 → x≤F t n) (hpos : 0<q)
    (he : F p n=n) (hc : odds p n=q) (hu : q≤17*6^h)
    (hm : ∀ k<h, 3^(4+12*k)<x) : False := by
  obtain ⟨hq,hl,hv,hg⟩ := Arg0 hx hn hp hband hpos he hc
  have hw : 1<h := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0<6) h'
    omega
  by_cases h₁ : h≤3
  · have ha := Nat.pow_le_pow_right (by decide : 0<6) h₁
    have hb := ring_rate_short (show FarSlope 8191 32000 from Arg1 8191)
      (by omega) (by omega) hl hv
    have := hm 1 hw
    omega
  by_cases h₂ : h≤8
  · have ha := Nat.pow_le_pow_right (by decide : 0<6) h₂
    have hb := ring_rate_short Arg2.1 (by omega) (by omega) hl hv
    have := hm 3 (by omega)
    omega
  have ht := (Nat.pow_le_pow_left hu 6).trans (ring_rate_pow (by omega))
  have := hm (h-1) (by omega)
  omega

theorem ring_rate_stop {x n p q h : ℕ} (hx : 196608≤x) (hn : 0<n) (hp : 0<p)
    (hband : ∀ t<p, F t n%2=1 → x≤F t n) (hpos : 0<q)
    (he : F p n=n) (hc : odds p n=q) (hu : q≤17*6^h)
    (hm : ∀ k<h, 3^(4+12*k)<x) : False :=
  ring_rate_stop_of ring_rate_delta affine_bound arc_separation hx hn hp hband hpos he hc hu hm

end
end Coverage.GcdAttack.Trio
