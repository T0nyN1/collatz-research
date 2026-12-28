import Coverage.ArcBrackets
import Coverage.SidPair
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Real Finset

def sidAt (q j t : ℕ) : ℝ := j*(t:ℝ)/(q*10^30)

def SidFine (x : ℝ) (z : ℕ) : Prop :=
  |x| ≤ 1 ∧
    10^24 * (|(∑ i ∈ range 12, x^i/i.factorial)-((z:ℝ)+1/2)/10^24|+
      |x|^12*(13/(Nat.factorial 12*12:ℝ))) ≤ 1/2

def SidTarget (p q : ℕ) : Prop :=
  ∀ η, ArcRoot q η →
    ∃ i j m n : ℕ, 50*i < q ∧ 50*j < q ∧ 50*m < q ∧ 50*n < q ∧
      0 < η^i+η^j-(η^m+η^n) ∧ 2*q*(η^i+η^j-(η^m+η^n)) < 3*Sep.delta p q

theorem sid_fine {x : ℝ} {z : ℕ} (h : SidFine x z) :
    (z:ℝ) ≤ 10^24*Real.exp x ∧ 10^24*Real.exp x ≤ (z:ℝ)+1 := by
  have he := Real.exp_bound h.1 (by decide : 0 < 12)
  norm_num only [Nat.cast_succ,Nat.cast_ofNat,show (12:ℝ)+1=13 by norm_num] at he
  let u := (∑ i ∈ range 12, x^i/i.factorial)-((z:ℝ)+1/2)/10^24
  have hl := neg_le_abs u
  have hu := le_abs_self u
  have hb := h.2
  have ht := (neg_le_abs _).trans he
  have hm := (le_abs_self _).trans he
  unfold u at hl hu
  constructor <;> linarith only [hl,hu,hb,ht,hm]

theorem sid_edge_of (D : type_of% @arc_brackets) {q j z : ℕ} {η : ℝ} (e : ArcRoot q η)
    (hq : 0 < q)
    (hl : SidFine (sidAt q j 693147180559945309417232121458) z)
    (hu : SidFine (sidAt q j 693147180559945309417232121459) z) :
    (z:ℝ) ≤ 10^24*η^j ∧ 10^24*η^j ≤ (z:ℝ)+1 := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := D
  norm_num [Sep.delta] at ha hb hc hd
  have h₀ : (693147180559945309417232121458:ℝ) ≤ 10^30*log 2 := by
    linarith only [ha,hb,hc,hd]
  have h₁ : 10^30*log 2 ≤ (693147180559945309417232121459:ℝ) := by
    linarith only [ha,hb,hc,hd]
  have hη := zero_lt_one.trans e.one
  have hf : log 2 = q*log η := by rw [←log_pow,e.eq]
  rw [hf] at h₀ h₁
  have hp : (0:ℝ) < q := by positivity
  have eq : η^j=Real.exp (j*log η) := by rw [Real.exp_nat_mul,Real.exp_log hη]
  rw [eq]
  constructor
  · apply (sid_fine hl).1.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    unfold sidAt
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) j)]
  apply le_trans _ (sid_fine hu).2
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  unfold sidAt
  rw [le_div_iff₀ (by positivity)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) j)]

theorem sid_edge {q j z : ℕ} {η : ℝ} (e : ArcRoot q η) (hq : 0 < q)
    (hl : SidFine (sidAt q j 693147180559945309417232121458) z)
    (hu : SidFine (sidAt q j 693147180559945309417232121459) z) :
    (z:ℝ) ≤ 10^24*η^j ∧ 10^24*η^j ≤ (z:ℝ)+1 :=
  sid_edge_of arc_brackets e hq hl hu
end
end Coverage.Direct
