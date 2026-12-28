import Coverage.SidDual
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Real Finset

theorem sid_slope {q : ℕ} {η : ℝ} (e : ArcRoot q η) (h : 306 ≤ q) :
    q*(η-1) ≤ (7:ℝ)/10 := by
  have hq : (306:ℝ) ≤ q := by exact_mod_cast h
  have hq' : 0 < (q:ℝ) := by linarith only [hq]
  have hη := zero_lt_one.trans e.one
  have hb := one_add_mul_le_pow (by linarith : -2 ≤ η-1) q
  rw [show 1+(η-1)=η by ring,e.eq] at hb
  have hu : 306*(η-1) ≤ 1 := by
    linarith only [hb,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr e.one.le)]
  have hl := Real.one_sub_inv_le_log_of_pos hη
  have ht := mul_le_mul_of_nonneg_left hl hη.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ hη.ne'] at ht
  have hf := mul_le_mul_of_nonneg_left ht hq'.le
  rw [mul_left_comm,←log_pow,e.eq] at hf
  linarith only [hf,hu,mul_le_mul_of_nonneg_left log_two_lt_d9.le hη.le]

theorem sid_even (C : type_of% @sid_column) (A : type_of% @arc_mass)
    {p q k : ℕ} {y a : ℕ → ℤ} {η : ℝ} (b : ArcBand p q) (d : SidData p q k y a)
    (e : ArcRoot q η) (hk : k ≤ q) (hs : 3 ≤ k)
    (hp : ∀ r < q, 0 < sidFour q 0 2 1 1 y r) :
    2*arcMass q η a ≤ 3*arcMass q η (sidFour q 0 2 1 1 y) := by
  have hu : arcMass q η (arcShift q 0 a) + arcMass q η (arcShift q 2 a) ≤
      3*arcMass q η (sidFour q 0 2 1 1 y) := by
    unfold arcMass
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro r hr
    rw [←mul_add,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_lt_one.trans e.one).le _)
    have hh := mem_range.mp hr
    have h₀ := (C b d hk (show 0 < k by omega)).bit _ hh
    have h₂ := (C b d hk (show 2 < k by omega)).bit _ hh
    have h₃ := hp _ hh
    unfold sidFour at *
    exact_mod_cast (show arcShift q 0 a r + arcShift q 2 a r ≤
      3*(arcShift q 0 y r+arcShift q 2 y r-(arcShift q 1 y r+arcShift q 1 y r)) by omega)
  rw [A e (by omega : 0 ≤ q),A e (by omega : 2 ≤ q),pow_zero,one_mul] at hu
  have hm := (Nat.cast_nonneg q).trans (arc_mass_pos e (fun r hr =>
    (show 0 < a r from (d.low r hr).1)))
  linarith only [hu,mul_le_mul_of_nonneg_right (one_le_pow₀ e.one.le (n:=2)) hm]

theorem sid_square_of (M : type_of% @sid_mass) (D : type_of% @sid_dual)
    (C : type_of% @sid_column) (A : type_of% @arc_mass)
    {p q k : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : SidData p q k y a)
    (hk : k ≤ q) (hs : 3 ≤ k) : 4*q*Sep.delta p q < 1 := by
  have := b.size
  have hq : 0 < q := by omega
  have hq' : 0 < (q:ℝ) := by positivity
  obtain ⟨η,e⟩ := arc_root_ex hq
  have he : η^0+η^2-(η^1+η^1)=(η-1)^2 := by ring
  have ho := sq_pos_of_pos (sub_pos.mpr e.one)
  obtain ⟨hf,hp⟩ := D b d e hk (by omega : 0 < k) (by omega : 2 < k)
    (by omega : 1 < k) (by omega : 1 < k) (he.symm ▸ ho)
  have hb := sid_even C A b d e hk hs hp
  rw [hf,he] at hb
  have h₁ : 2*Sep.delta p q ≤ q*(η-1)^2 := by
    apply le_of_mul_le_mul_right _ (hq'.trans_le (arc_mass_pos e d.pos))
    linarith only [M b d e,mul_le_mul_of_nonneg_left hb hq'.le]
  have h₂ := pow_le_pow_left₀ (mul_nonneg hq'.le (sub_nonneg.mpr e.one.le)) (sid_slope e b.size) 2
  linarith only [mul_le_mul_of_nonneg_left h₁ hq'.le,h₂]

theorem sid_square {p q k : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : SidData p q k y a)
    (hk : k ≤ q) (hs : 3 ≤ k) : 4*q*Sep.delta p q < 1 :=
  sid_square_of sid_mass sid_dual sid_column arc_mass b d hk hs
end
end Coverage.Direct
