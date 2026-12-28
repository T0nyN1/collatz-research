import Coverage.ArcTrich
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def arcWide (h : ℕ) (f : ℕ → ℤ) (r : ℕ) :=
  f (r-0*h) - 2*f (r-1*h) + f (r-3*h) + f (r-5*h) - 2*f (r-8*h) + f (r-11*h) + f (r-13*h) - 2*f (r-15*h) + f (r-16*h)

def arcBase (p q : ℕ) (y a : ℕ → ℤ) (r : ℕ) := y r+2*a (q+r-p)

theorem arc_flat {p q r : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (hr : 3*p ≤ 4*q+r) :
    arcWide 1 (arcBase p q y a) r = arcSix q y r+2*arcSix q a (q+r-p) := by
  have := b.size
  have := b.low
  have hy : ∀ j ≤ 16, arcShift q j y r = y (r-j) := by
    intro j hj
    simp [arcShift,arcAt,arcSc,show j ≤ r from by omega]
  have ha : ∀ j ≤ 16, arcShift q j a (q+r-p) = a (q+(r-j)-p) := by
    intro j hj
    simp [arcShift,arcAt,arcSc,show j ≤ q+r-p from by omega,
      show q+r-p-j = q+(r-j)-p from by omega]
  unfold arcSix arcWide arcBase
  rw [hy 0 (by decide),ha 0 (by decide),
    hy 1 (by decide),ha 1 (by decide),
    hy 3 (by decide),ha 3 (by decide),
    hy 5 (by decide),ha 5 (by decide),
    hy 8 (by decide),ha 8 (by decide),
    hy 11 (by decide),ha 11 (by decide),
    hy 13 (by decide),ha 13 (by decide),
    hy 15 (by decide),ha 15 (by decide),
    hy 16 (by decide),ha 16 (by decide)]
  simp only [mul_one]
  ring

theorem arc_quiet_of (E : type_of% @arc_error) (D : type_of% @arc_pairs)
    {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (hs : ArcSmall p q 6 (arcSix q y)) :
    ∀ r < q, 3*p ≤ 4*q+r → arcWide 1 (arcBase p q y a) r = 0 := by
  intro r hr hh
  have := b.low
  have hp : p ≤ q+r := by omega
  have sig := (E b d).2
  obtain ⟨hx,_,_,he,_,_,hz⟩ := D b sig (show ArcHigh p q r from ⟨hr,hp⟩)
  have ha := sig.bound _ hx
  have hu := (hs r hr).1 hp
  norm_num [arcLow] at hu
  rcases hz with ⟨_,hz,hy,he'⟩|⟨hm,_⟩
  · have hv := (hs _ hz.1).1 hz.2
    norm_num [arcLow] at hv
    rw [arc_flat b hh,← show arcJump p q r=q+r-p by simp [arcJump,hp]]
    omega
  omega

theorem arc_quiet {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (hs : ArcSmall p q 6 (arcSix q y)) :
    ∀ r < q, 3*p ≤ 4*q+r → arcWide 1 (arcBase p q y a) r = 0 :=
  arc_quiet_of arc_error arc_pairs b d hs
end
end Coverage.Direct
