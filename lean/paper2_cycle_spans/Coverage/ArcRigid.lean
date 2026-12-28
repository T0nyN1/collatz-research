import Coverage.ArcPeak
import Coverage.ArcDilate
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem arc_dilated_min {q h : ℕ} {η : ℝ} (e : ArcRoot q η)
    (hh : q ≤ 200*h) : (1:ℝ) ≤ 400^6 * arcFactor6 (η^h) := by
  have ht : 1 ≤ q*2*(η-1) := by
    have hp := arc_pow_diff (k:=q) e
    rw [e.eq] at hp
    linarith only [hp]
  have hm := mul_le_mul_of_nonneg_right
    (show (q:ℝ) ≤ 200*h by exact_mod_cast hh) (sub_nonneg.mpr e.one.le)
  have hn := one_add_mul_le_pow (by linarith [e.one] : -2 ≤ η-1) h
  rw [show 1+(η-1)=η by ring] at hn
  have h0 : 1/400 ≤ η^h-1 := by linarith only [ht,hm,hn]
  have hv : ∀ j : ℕ, 1 ≤ j → 1/400 ≤ (η^h)^j-1 := by
    intro j hj
    have h1 := pow_le_pow_right₀ (show 1 ≤ η^h from one_le_pow₀ e.one.le) hj
    rw [pow_one] at h1
    linarith only [h0,h1]
  unfold arcFactor6
  calc
    (1:ℝ) = 400^6*((1/400)*(1/400)*(1/400)*(1/400)*(1/400)*(1/400)) := by norm_num
    _ ≤ _ := by
      have ha := hv 1 (by decide)
      have hb := hv 2 (by decide)
      have hc := hv 3 (by decide)
      have hd := hv 4 (by decide)
      have he := hv 5 (by decide)
      have ha' := le_trans (by norm_num : (0:ℝ) ≤ 1/400) ha
      have hb' := le_trans (by norm_num : (0:ℝ) ≤ 1/400) hb
      have hc' := le_trans (by norm_num : (0:ℝ) ≤ 1/400) hc
      have hd' := le_trans (by norm_num : (0:ℝ) ≤ 1/400) hd
      have he' := le_trans (by norm_num : (0:ℝ) ≤ 1/400) he
      gcongr

theorem arc_term_err {p q r j h : ℕ} {η X : ℝ} {y a : ℕ → ℤ}
    (b : ArcBand p q) (d : ArcData p q y a) (e : ArcRoot q η)
    (hp : ∀ s < q, X-2*q ≤ η^s*(y s:ℝ) ∧ η^s*(y s:ℝ) ≤ X)
    (hr : r < q) (hj : j*h ≤ r) :
    -(8*q:ℝ) ≤ (η^h)^j * X - η^r*(arcBase p q y a (r-j*h):ℝ) ∧
    (η^h)^j * X - η^r*(arcBase p q y a (r-j*h):ℝ) ≤ 8*q := by
  have := b.size
  have hq : (306:ℝ) ≤ q := by exact_mod_cast b.size
  have lo := b.low
  have hp' := hp (r-j*h) (by omega)
  have hx := arc_root_range e (hj.trans hr.le)
  have hr' := arc_root_range e hr.le
  have ha := d.low (q+(r-j*h)-p) (by omega)
  have h₁ : (1:ℝ) ≤ a (q+(r-j*h)-p) := by exact_mod_cast ha.1
  have h₂ : (a (q+(r-j*h)-p):ℝ) ≤ 2 := by exact_mod_cast ha.2
  have h₃ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hr'.1)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hr'.1)
  have h₅ := mul_le_mul_of_nonneg_left hp'.1 (zero_le_one.trans hx.1)
  have h₆ := mul_le_mul_of_nonneg_left hp'.2 (zero_le_one.trans hx.1)
  have h₇ := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α:=ℝ) q)
  have he : η^(j*h) * η^(r-j*h) = η^r := by rw [←pow_add,Nat.add_sub_of_le hj]
  rw [←mul_assoc,he] at h₅ h₆
  rw [←pow_mul,mul_comm h j,arcBase]
  push_cast
  constructor <;> linarith only [h₃,h₄,h₅,h₆,h₇,hr'.1,hr'.2,hq]

set_option maxHeartbeats 1600000 in
theorem arc_compare {q r h : ℕ} {η X : ℝ} {f : ℕ → ℤ}
    (hz : arcWide h f r = 0)
    (ht : ∀ j ≤ 16, -(8*q:ℝ) ≤ (η^h)^j * X - η^r*(f (r-j*h):ℝ) ∧
      (η^h)^j * X - η^r*(f (r-j*h):ℝ) ≤ 8*q) :
    arcFactor6 (η^h) * X ≤ 96*q := by
  have hm := congrArg (fun n : ℤ => (n:ℝ)) hz
  unfold arcWide at hm
  push_cast at hm
  have hn := congrArg (fun z : ℝ => η^r*z) hm
  unfold arcFactor6
  linarith only [hn,(ht 0 (by decide)).2,
    (ht 1 (by decide)).1,
    (ht 3 (by decide)).2,
    (ht 5 (by decide)).2,
    (ht 8 (by decide)).1,
    (ht 11 (by decide)).2,
    (ht 13 (by decide)).2,
    (ht 15 (by decide)).1,
    (ht 16 (by decide)).2]

theorem arc_rigid_of (Q : type_of% @arc_quiet) (D : type_of% @arc_dilate)
    {p q : ℕ} {η X : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (e : ArcRoot q η) (hx : 0 ≤ X)
    (hp : ∀ s < q, X-2*q ≤ η^s*(y s:ℝ) ∧ η^s*(y s:ℝ) ≤ X)
    (hs : ArcSmall p q 6 (arcSix q y)) :
    X ≤ 96*400^6*q := by
  have := b.size
  have hi := b.high
  let h := q/100
  let r := q-1
  have hh : q ≤ 200*h := by unfold h;omega
  have hr : r<q := by unfold r;omega
  have hk : 3*p-4*q+16*h ≤ r := by unfold r h;omega
  have hz := D (m:=3*p-4*q) (q:=q) (f:=arcBase p q y a) h
    (fun s hs' he => Q b d hs s hs' (by omega)) r hr hk
  have hm := arc_compare (η:=η) (X:=X) (q:=q) hz (fun j hj =>
    arc_term_err b d e hp hr ((Nat.mul_le_mul_right h hj).trans (by omega)))
  have hd := mul_le_mul_of_nonneg_right (arc_dilated_min e hh) hx
  linarith only [hm,hd]

theorem arc_rigid {p q : ℕ} {η X : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (e : ArcRoot q η) (hx : 0 ≤ X)
    (hp : ∀ s < q, X-2*q ≤ η^s*(y s:ℝ) ∧ η^s*(y s:ℝ) ≤ X)
    (hs : ArcSmall p q 6 (arcSix q y)) :
    X ≤ 96*400^6*q :=
  arc_rigid_of arc_quiet arc_dilate b d e hx hp hs
end
end Coverage.Direct
