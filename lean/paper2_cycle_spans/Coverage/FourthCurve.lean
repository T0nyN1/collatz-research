import Coverage.FourthRank
import Coverage.SidSquare
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Finset

def curve (q : ℕ) (y : ℕ → ℤ) := sidFour q 0 2 1 1 y

theorem curve_rule {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) :
    ArcRule p q (curve q y) (curve q a) := by
  intro r hr
  have := b.band.size
  have h (j : ℕ) (hj : j ≤ q) := arc_shift b.band hj b.data.rule r hr
  simp only [curve,sidFour,mul_sub,mul_add,h 0 (by omega),h 2 (by omega),h 1 (by omega)]
  ring

theorem curve_mod {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) :
    y 0%8 = 1 := by
  have hq := b.band.size
  have hp := b.band.low
  have h0 : 0 < q := by omega
  have ht := b.data.rule 0 h0
  rw [arcFac,ite_eq_right (by omega),b.data.base] at ht
  have hd := b.down 0 h0 (by omega)
  have hl := (b.data.low _ (arc_lt b.band h0)).1
  have he := (b.data.parity _ (arc_lt b.band h0)).1
  rw [b.data.base] at hd
  omega

theorem curve_zero {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hu : 0 < curve q y 0) : 0 < curve q y (arcJump p q 0) := by
  have hq := b.band.size
  have hp := b.band.low
  have ht := curve_rule b 0 (by omega)
  rw [arcFac,ite_eq_right (by omega)] at ht
  have he (f : ℕ → ℤ) : curve q f 0 = f 0+2*f (q-2)-4*f (q-1) := by
    norm_num [curve,sidFour,arcShift,arcSc,arcAt]
    ring
  rw [he a,b.data.base] at ht
  have hh := curve_mod b
  have h₁ := b.data.low (q-1) (by omega)
  have h₂ := b.data.low (q-2) (by omega)
  have h₃ := (b.data.parity (q-1) (by omega)).2
  have h₄ := (b.data.parity (q-2) (by omega)).2
  by_contra! hf
  have hl : a (q-1) = 2 ∧ a (q-2) = 2 ∧ curve q y 0 = 1 := by omega
  have hy := h₃ hl.1
  have hz := h₄ hl.2.1
  have hv := hl.2.2
  rw [he y] at hv
  omega

theorem curve_step {p q r : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hr : r < q) (hu : 0 < curve q y r) : 0 < curve q y (arcJump p q r) := by
  rcases r.eq_zero_or_pos with h|h
  · subst r
    exact curve_zero b hu
  have ht := curve_rule b r hr
  have he : -2 ≤ curve q a r := by
    have h₁ := b.data.low r hr
    have h₂ := b.data.low (r-1) (by omega)
    have h₃ := b.data.low (arcAt q 2 r) (arc_at_lt (by have := b.band.size;omega) hr)
    simp only [curve,sidFour,arcShift,arcSc,ite_eq_left (show 0 ≤ r by omega),
      ite_eq_left (show 1 ≤ r by omega),one_mul]
    rw [show arcAt q 0 r=r by simp [arcAt],show arcAt q 1 r=r-1 by
      rw [arcAt,ite_eq_left (by omega)]]
    split <;> omega
  unfold arcFac at ht
  split at ht <;> omega

theorem curve_positive {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    {u : ℕ} (hu : u < q) (hp : 0 < curve q y u) : ∀ r < q, 0 < curve q y r := by
  intro r hr
  obtain ⟨t,_,ht⟩ := b.band.reach u hu r hr
  have ha (n : ℕ) : (arcJump p q)^[n] u < q ∧ 0 < curve q y ((arcJump p q)^[n] u) := by
    induction n with
    | zero => exact ⟨hu,hp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨arc_lt b.band ih.1,curve_step b ih.1 ih.2⟩
  exact ht ▸ (ha t).2

theorem curve_dual {p q : ℕ} {y a : ℕ → ℤ} {η : ℝ} (b : Board p q y a)
    (e : ArcRoot q η) :
    arcMass q η (curve q y) = (η-1)^2*arcMass q η y ∧
    ∀ r < q, 0 < curve q y r := by
  have hq := b.band.size
  have he : arcMass q η (curve q y) = (η-1)^2*arcMass q η y := by
    calc
      _ = arcMass q η (arcShift q 0 y) + arcMass q η (arcShift q 2 y) -
          (arcMass q η (arcShift q 1 y) + arcMass q η (arcShift q 1 y)) := by
        unfold arcMass curve sidFour
        simp only [Int.cast_sub,Int.cast_add,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
      _ = _ := by
        rw [arc_mass e (by omega : 0 ≤ q),arc_mass e (by omega : 2 ≤ q),
          arc_mass e (by omega : 1 ≤ q)]
        ring
  refine ⟨he,?_⟩
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hp : 0 < arcMass q η (curve q y) := he.symm ▸
    mul_pos (sq_pos_of_pos (sub_pos.mpr e.one)) (hq'.trans_le (arc_mass_pos e b.data.pos))
  have h₁ : ∃ r < q, 0 < curve q y r := by
    by_contra! h
    exact hp.not_ge (sum_nonpos fun s hs =>
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (zero_lt_one.trans e.one).le _)
        (Int.cast_nonpos.mpr (h s (mem_range.mp hs))))
  obtain ⟨r,hr,hh⟩ := h₁
  exact curve_positive b hr hh

theorem curve_strict {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) :
    ∀ r < q, 0 < curve q y r := by
  obtain ⟨η,e⟩ := arc_root_ex (by have := b.band.size;omega : 0 < q)
  exact (curve_dual b e).2

end Coverage.CoprimeAttack.Fourth
