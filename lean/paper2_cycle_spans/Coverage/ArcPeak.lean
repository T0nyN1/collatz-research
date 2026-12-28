import Coverage.ArcLower
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

theorem arc_drift (B : type_of% @arc_balance) {p q r : ℕ} {η : ℝ} {y a : ℕ → ℤ}
    (b : ArcBand p q) (d : ArcData p q y a) (e : ArcRoot q η) (hr : r<q) :
    η^(arcJump p q r) * (y (arcJump p q r):ℝ) ≤ η^r*(y r:ℝ)+2 := by
  have lo := b.low
  have hi := b.high
  have := b.size
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨hb,hl,_⟩ := B b d e
  have h0 := hq.trans_le (arc_mass_pos e d.pos)
  have hη : 3 < η^p :=
    lt_of_sub_pos (pos_of_mul_pos_left (hb.symm ▸ hq.trans_le hl :
      0 < (η^p-3)*arcMass q η y) h0.le)
  have hj : arcJump p q r=arcAt q (p-q) r := by
    unfold arcJump arcAt
    split_ifs <;> omega
  have hs : 2*η^(p-q)=η^p := by rw [←e.eq,←pow_add,show q+(p-q)=p by omega]
  have he := congrArg (fun n : ℤ => (n:ℝ)) (arc_fac_eq b d hr)
  push_cast at he
  have h₁ : η^p*(η^(arcJump p q r) * (y (arcJump p q r):ℝ)) =
      3*(η^r*(y r:ℝ))+η^r*(a r:ℝ) := by
    rw [hj,←hs,mul_assoc,←arc_term e (by omega),←mul_assoc,
      mul_comm (2:ℝ),mul_assoc,he]
    ring
  have hk := arc_lt b hr
  have h₂ := arc_root_range e hr.le
  have h₃ : (0:ℝ) < y (arcJump p q r) := by exact_mod_cast d.pos _ hk
  have h₄ : (0:ℝ) < η := lt_trans zero_lt_one e.one
  have h₅ := mul_le_mul_of_nonneg_left
    (by exact_mod_cast (d.low r hr).2 : (a r:ℝ) ≤ 2) (pow_nonneg h₄.le r)
  linarith only [h₁,h₂.2,h₅,mul_le_mul_of_nonneg_right hη.le
    (by positivity : 0 ≤ η^(arcJump p q r) * (y (arcJump p q r):ℝ))]

theorem arc_span_est (B : type_of% @arc_balance)
    {p q r s : ℕ} {η : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q)
    (d : ArcData p q y a) (e : ArcRoot q η) (hr : r < q) (hs : s < q) :
    η^s*(y s:ℝ) ≤ η^r*(y r:ℝ)+2*q := by
  obtain ⟨n,hl,hn⟩ := b.reach r hr s hs
  have hu (k : ℕ) :
      let t := (arcJump p q)^[k] r
      t < q ∧ η^t*(y t:ℝ) ≤ η^r*(y r:ℝ)+2*k := by
    induction k with
    | zero => simpa using hr
    | succ k ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      refine ⟨arc_lt b ih.1,(arc_drift B b d e ih.1).trans ?_⟩
      push_cast
      linarith only [ih.2]
  have hm := (hu n).2
  rw [hn] at hm
  exact hm.trans (by gcongr)

theorem arc_peak_of (B : type_of% @arc_balance) (L : type_of% @arc_lower)
    {p q : ℕ} {η : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (e : ArcRoot q η) (ha : a 0=1) :
    ∃ X : ℝ, (q:ℝ)^4 ≤ 60*X ∧ ∀ s < q, X-2*q ≤ η^s*(y s:ℝ) ∧ η^s*(y s:ℝ) ≤ X := by
  have := b.size
  have hq : 0 < q := by omega
  have hq' : (0:ℝ) < q := by positivity
  obtain ⟨r,hr,hmax⟩ := exists_max_image (range q) (fun s => η^s*(y s:ℝ))
    (nonempty_range_iff.mpr hq.ne')
  refine ⟨η^r*(y r:ℝ),?_,fun s hs => ⟨?_,hmax _ (mem_range.mpr hs)⟩⟩
  · have hm : arcMass q η y ≤ q*(η^r*(y r:ℝ)) := by
      calc
        _ ≤ ∑ _s ∈ range q, η^r*(y r:ℝ) := sum_le_sum hmax
        _ = _ := by simp
    apply le_of_mul_le_mul_left _ hq'
    linarith only [hm,(L b d e ha).1]
  linarith only [arc_span_est B b d e hs (mem_range.mp hr)]

theorem arc_peak {p q : ℕ} {η : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (e : ArcRoot q η) (ha : a 0=1) :
    ∃ X : ℝ, (q:ℝ)^4 ≤ 60*X ∧ ∀ s < q, X-2*q ≤ η^s*(y s:ℝ) ∧ η^s*(y s:ℝ) ≤ X :=
  arc_peak_of arc_balance arc_lower b d e ha
end
end Coverage.Direct
