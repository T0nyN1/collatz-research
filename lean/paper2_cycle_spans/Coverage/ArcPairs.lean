import Coverage.ArcError
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def ArcHigh (p q r : ℕ) := r < q ∧ p ≤ q+r

theorem arc_even {p q r : ℕ} {u v : ℕ → ℤ} {R : ℤ} (d : ArcSignal p q R u v)
    (h : ArcHigh p q r) :
    u r = 2*(u r/2) ∧ u (arcJump p q r) = 3*(u r/2) := by
  have he := d.rule r h.1
  rw [arcFac,ite_eq_left h.2,d.quiet _ h.1 h.2] at he
  omega

theorem arc_pairs {p q r : ℕ} {u v : ℕ → ℤ} {R : ℤ} (b : ArcBand p q)
    (d : ArcSignal p q R u v) (h : ArcHigh p q r) :
    let x := arcJump p q r
    let z := arcJump p q x
    let t := arcJump p q z
    x < q ∧ z < q ∧ ¬ p ≤ q+x ∧ u r = 2*(u r/2) ∧ u x = 3*(u r/2) ∧
    4*u z = 3*u x+v x ∧
    ((3*p ≤ 4*q+r ∧ ArcHigh p q z ∧ u z = 2*(u z/2) ∧ 8*(u z/2) = 9*(u r/2)+v x) ∨
     (4*q+r < 3*p ∧ ¬ p ≤ q+z ∧ ArcHigh p q t ∧ u t = 2*(u t/2) ∧
       32*(u t/2) = 27*(u r/2)+3*v x+4*v z)) := by
  intro x z t
  have lo := b.low
  have hi := b.high
  obtain ⟨hr,hp⟩ := h
  have hx : x < q := arc_lt b hr
  have hz : z < q := arc_lt b hx
  have ht : t < q := arc_lt b hz
  have ex : x = q+r-p := by simp [x,arcJump,hp]
  have hx' : ¬ p ≤ q+x := by omega
  have ez : z = 2*q+x-p := by simp [z,arcJump,hx']
  have ⟨eu,ev⟩ := arc_even d (show ArcHigh p q r from ⟨hr,hp⟩)
  change u x = 3*(u r/2) at ev
  have ew := d.rule x hx
  rw [arcFac,ite_eq_right hx'] at ew
  change 4*u z = 3*u x+v x at ew
  refine ⟨hx,hz,hx',eu,ev,ew,?_⟩
  by_cases hy : p ≤ q+z
  · have hh : ArcHigh p q z := ⟨hz,hy⟩
    have e := (arc_even d hh).1
    exact Or.inl ⟨by omega,hh,e,by omega⟩
  have et : t = 2*q+z-p := by simp [t,arcJump,hy]
  have hh : ArcHigh p q t := ⟨ht,by omega⟩
  have e := (arc_even d hh).1
  have ew' := d.rule z hz
  rw [arcFac,ite_eq_right hy] at ew'
  change 4*u t = 3*u z+v z at ew'
  exact Or.inr ⟨by omega,hy,hh,e,by omega⟩
end
end Coverage.Direct
