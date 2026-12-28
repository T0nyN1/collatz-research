import Coverage.FourthCurve
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Finset

theorem curve_cost {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hp : ∀ r < q, 0 < curve q y r) {r : ℕ} (hr : r < q) :
    a r+arcShift q 2 a r ≤ 3*curve q y r+(if r < 2 then 3 else 0) := by
  have hq := b.band.size
  have h₀ := b.data.low _ hr
  have h₂ := b.data.low _ (arc_at_lt (by omega : 2 ≤ q) hr)
  have hu := hp _ hr
  by_cases h : r < 2
  · rw [ite_eq_left h,arcShift,arcSc,ite_eq_right (by omega)]
    omega
  have h₁ := (b.data.parity _ hr).1
  have h₃ := (b.data.parity _ (arc_at_lt (by omega : 2 ≤ q) hr)).1
  rw [ite_eq_right h,arcShift,arcSc,ite_eq_left (by omega)]
  simp only [curve,sidFour,arcShift,arcSc,ite_eq_left (show 0 ≤ r by omega),
    ite_eq_left (show 2 ≤ r by omega),show arcAt q 0 r = r by simp [arcAt],one_mul] at hu ⊢
  omega

theorem curve_price {p q : ℕ} {y a : ℕ → ℤ} {η : ℝ} (b : Board p q y a)
    (e : ArcRoot q η) (hp : ∀ r < q, 0 < curve q y r) {r : ℕ} (hr : r < q) :
    η^r*a r + η^r*arcShift q 2 a r ≤ 3*(η^r*curve q y r)+
      (if r = 0 then 6 else 0)+(if r = 1 then 6 else 0) := by
  have hη := zero_lt_one.trans e.one
  have ho : η^r ≤ 2 :=
    (pow_le_pow_right₀ e.one.le hr.le).trans_eq e.eq
  have hc := curve_cost b hp hr
  by_cases hh : r < 2
  · rw [ite_eq_left hh] at hc
    have he : (a r:ℝ)+arcShift q 2 a r ≤ 3*(curve q y r:ℝ)+3 := by exact_mod_cast hc
    have ha := mul_le_mul_of_nonneg_left he (pow_nonneg hη.le r)
    split_ifs <;> first | omega | linarith only [ho,ha]
  rw [ite_eq_right hh,add_zero] at hc
  have he : (a r:ℝ)+arcShift q 2 a r ≤ 3*(curve q y r:ℝ) := by exact_mod_cast hc
  rw [ite_eq_right (by omega : r ≠ 0),ite_eq_right (by omega : r ≠ 1)]
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg hη.le r)]

theorem curve_even {p q : ℕ} {y a : ℕ → ℤ} {η : ℝ} (b : Board p q y a)
    (e : ArcRoot q η) (hp : ∀ r < q, 0 < curve q y r) :
    40*arcMass q η a ≤ 61*arcMass q η (curve q y) := by
  have hq := b.band.size
  have hc := sum_le_sum (s:=range q) (fun r hr => curve_price b e hp (mem_range.mp hr))
  simp only [sum_add_distrib,←mul_sum,sum_ite_eq',mem_range,
    ite_eq_left (by omega : 0 < q),ite_eq_left (by omega : 1 < q)] at hc
  change arcMass q η a+arcMass q η (arcShift q 2 a) ≤
    3*arcMass q η (curve q y)+6+6 at hc
  rw [arc_mass e (by omega : 2 ≤ q)] at hc
  have hm := (Nat.cast_nonneg q).trans
    (arc_mass_pos e (fun r hr => (show 0 < a r from (b.data.low r hr).1)))
  have hq' : (306:ℝ) ≤ q := by exact_mod_cast hq
  linarith only [hc,hq',arc_mass_pos e hp,
    mul_le_mul_of_nonneg_right (one_le_pow₀ e.one.le (n:=2)) hm]

theorem curve_small {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) :
    4*q*Sep.delta p q < 1 := by
  have hq := b.band.size
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨η,e⟩ := arc_root_ex (show 0 < q by omega)
  obtain ⟨hf,hp⟩ := curve_dual b e
  have hb := curve_even b e hp
  rw [hf] at hb
  have h₁ : 120*Sep.delta p q ≤ 61*q*(η-1)^2 := by
    apply le_of_mul_le_mul_right _ (hq'.trans_le (arc_mass_pos e b.data.pos))
    linarith only [sid_mass b.band b.data e,mul_le_mul_of_nonneg_left hb hq'.le]
  have h₂ := pow_le_pow_left₀ (mul_nonneg hq'.le (sub_nonneg.mpr e.one.le))
    (sid_slope e hq) 2
  linarith only [mul_le_mul_of_nonneg_left h₁ hq'.le,h₂]

theorem fourth_small {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    4*q*Sep.delta p q < 1 := by
  obtain ⟨y,a,b,_⟩ := four_data hx hb l
  exact curve_small b

end Coverage.CoprimeAttack.Fourth
