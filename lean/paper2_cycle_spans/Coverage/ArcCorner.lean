import Coverage.ArcTrich
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem arc_four_start {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (ha : a 0=1) : arcFour q a 0 = -1 := by
  have := b.size
  have := b.high
  have hm : ∀ j : ℕ, 0 < j → j ≤ 16 → arcShift q j a 0 = 2 := by
    intro j hj he
    have h : a (q-j)=1 := d.high _ (by omega) (by omega)
    simp [arcShift,arcSc,arcAt,show ¬ j ≤ 0 from by omega,h]
  unfold arcFour
  rw [hm 1 (by decide) (by decide),
    hm 2 (by decide) (by decide),
    hm 4 (by decide) (by decide),
    hm 7 (by decide) (by decide),
    hm 9 (by decide) (by decide),
    hm 10 (by decide) (by decide),
    hm 11 (by decide) (by decide)]
  norm_num [arcShift,arcSc,arcAt,ha]

theorem arc_corner_of (E : type_of% @arc_error) (T0 : type_of% @arc_trich)
    {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a) (ha : a 0=1) :
    (∀ r < q, 0 < arcFour q y r) ∨ (∀ r < q, arcFour q y r < 0) := by
  have sig := (E b d).1
  rcases T0 b sig (by decide) with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  have := b.size
  have lo := b.low
  have hi := b.high
  have hr : ArcHigh p q (p-q) := ⟨by omega,by omega⟩
  have hz := (h _ hr.1).1 hr.2
  norm_num [arcLow] at hz
  have hj : arcJump p q (p-q)=0 := by rw [arcJump,ite_eq_left hr.2];omega
  have he := (arc_even sig hr).2
  rw [hj,hz] at he
  have hu := sig.rule 0 (by omega)
  rw [arcFac,ite_eq_right (by omega),he,arc_four_start b d ha] at hu
  omega

theorem arc_corner {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (ha : a 0=1) : (∀ r < q, 0 < arcFour q y r) ∨ (∀ r < q, arcFour q y r < 0) :=
  arc_corner_of arc_error arc_trich b d ha
end
end Coverage.Direct
