import Coverage.SidCoprime
import Coverage.ArcSeparation
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Shade Real

def SidRow (M Q A B : ℕ) : Prop :=
  (0 ≤ Sep.delta M Q ∧ 25*Q ≤ 69*A ∧ 100*B*Sep.delta M Q ≤ 69) ∨
  (Sep.delta M Q ≤ 0 ∧ A < B ∧
    25*Q-100*(A:ℝ)^2*Sep.delta M Q ≤ 69*A ∧ 25*Q-100*(B:ℝ)^2*Sep.delta M Q ≤ 69*B)

theorem sid_chord {x l h d u : ℝ} (hd : d ≤ 0) (hs : l < h) (ha : l ≤ x) (hb : x ≤ h)
    (hl : u-100*l^2*d ≤ 69*l) (hu : u-100*h^2*d ≤ 69*h) :
    u-100*x^2*d ≤ 69*x := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb)
  have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha)
  have h₃ := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)) hd
  linarith only [h₁,h₂,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.le) h₃]

theorem sid_between {p q M Q A B : ℕ} (hq : 0 < q) (hl : 0 < Sep.delta p q)
    (hu : 4*q*Sep.delta p q < 1) (ha : A ≤ q) (hb : q ≤ B) (h : SidRow M Q A B) :
    |(Q:ℝ)*Sep.delta p q - (q:ℝ)*Sep.delta M Q| < log 2 := by
  have hq' : (0:ℝ) < q := by positivity
  have hQ : (0:ℝ) ≤ Q := Nat.cast_nonneg _
  have hlog : (69:ℝ) < 100*log 2 := by linarith only [log_two_gt_d9]
  have ha' : (A:ℝ) ≤ q := by exact_mod_cast ha
  have hb' : (q:ℝ) ≤ B := by exact_mod_cast hb
  have h₁ := mul_le_mul_of_nonneg_left hu.le hQ
  have hh := mul_nonneg hQ hl.le
  rw [abs_lt]
  rcases h with ⟨hd,hs,he⟩|⟨hd,hs,he,hf⟩
  · have hs' : 25*(Q:ℝ) ≤ 69*A := by exact_mod_cast hs
    constructor
    · linarith only [hlog,hh,he,mul_le_mul_of_nonneg_right hb' hd]
    apply lt_of_mul_lt_mul_left _ hq'.le
    linarith only [h₁,hs',ha',mul_nonneg (sq_nonneg (q:ℝ)) hd,mul_lt_mul_of_pos_left hlog hq']
  have h₂ := sid_chord hd (by exact_mod_cast hs) ha' hb' he hf
  constructor
  · linarith only [hlog,hh,mul_nonpos_of_nonneg_of_nonpos hq'.le hd]
  apply lt_of_mul_lt_mul_left _ hq'.le
  linarith only [h₁,h₂,mul_lt_mul_of_pos_left hlog hq']

theorem sid_guard_of (C : type_of% @sid_coprime)
    {p q M Q A B : ℕ} (b : ArcBand p q) (hl : 0 < Sep.delta p q)
    (hu : 4*q*Sep.delta p q < 1) (ha : A ≤ q) (hb : q ≤ B)
    (hc : Q.Coprime M) (h : SidRow M Q A B) : p=M ∧ q=Q := by
  have := b.size
  have hq : 0 < q := by omega
  have he : Q*p=q*M := by
    by_contra hn
    have hr := mul_le_mul_of_nonneg_right (unequal_nat_gap hn) (by positivity : 0 ≤ log 2)
    rw [one_mul,←abs_of_nonneg (by positivity : 0 ≤ log 2),←abs_mul] at hr
    have ht : (↑(Q*p:ℕ)-↑(q*M:ℕ):ℝ)*log 2=(Q:ℝ)*Sep.delta p q-(q:ℝ)*Sep.delta M Q := by
      unfold Sep.delta
      push_cast
      ring
    rw [ht,abs_of_nonneg (by positivity : 0 ≤ log 2)] at hr
    exact (sid_between hq hl hu ha hb h).not_ge hr
  have h₁ := (C b).dvd_of_dvd_mul_right (show q ∣ Q*p by rw [he];exact dvd_mul_right _ _)
  have h₂ := hc.dvd_of_dvd_mul_right (show Q ∣ q*M by rw [←he];exact dvd_mul_right _ _)
  have h₃ := Nat.dvd_antisymm h₁ h₂
  subst Q
  exact ⟨Nat.mul_left_cancel hq he,rfl⟩

theorem sid_guard {p q M Q A B : ℕ} (b : ArcBand p q) (hl : 0 < Sep.delta p q)
    (hu : 4*q*Sep.delta p q < 1) (ha : A ≤ q) (hb : q ≤ B)
    (hc : Q.Coprime M) (h : SidRow M Q A B) : p=M ∧ q=Q :=
  sid_guard_of sid_coprime b hl hu ha hb hc h
end
end Coverage.Direct
