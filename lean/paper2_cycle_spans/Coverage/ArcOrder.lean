import Coverage.ArcLift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

theorem arc_strict {p q i j : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ}
    (d : ArcTrace p q r y a) (hr : r i=r j) (hy : y i<y j) (t : ℕ) :
    r (i+t) = r (j+t) ∧ y (i+t) < y (j+t) := by
  induction t with
  | zero => exact ⟨hr,hy⟩
  | succ t ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc]
    refine ⟨by rw [d.next,d.next,ih.1],?_⟩
    have hi := d.step (i+t)
    have hj := d.step (j+t)
    rw [ih.1] at hi
    have ha := d.low (i+t)
    have hb := d.low (j+t)
    unfold arcFac at hi hj
    split_ifs at hi hj <;> omega

theorem arc_no_rise {p q i j : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ}
    (d : ArcTrace p q r y a) (hi : i<q) (hr : r i=r j) : ¬y i<y j := by
  intro h
  let k := j+q-i
  have he : i+k=j+q := by unfold k;omega
  have h1 : r i=r (i+k) := by rw [he,d.rp j,hr]
  have h2 : y i<y (i+k) := by rw [he,d.yp j]; exact h
  have hm (t : ℕ) : y i+t ≤ y (i+t*k) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hs := (arc_strict d h1 h2 (t*k)).2
      rw [show i+k+t*k=i+(t+1)*k by ring] at hs
      push_cast
      omega
  have ht := hm q
  have hp : y (i+q*k)=y i := by
    rw [mul_comm q k]
    simpa using d.yp.nat_mul k i
  rw [hp] at ht
  omega

theorem arc_order {p q : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ}
    (d : ArcTrace p q r y a) :
    Set.InjOn r (range q : Finset ℕ) := by
  intro i hi j hj h
  have hx := mem_range.mp hi
  have hz := mem_range.mp hj
  exact d.unique i hx j hz
    (le_antisymm (le_of_not_gt (arc_no_rise d hz h.symm)) (le_of_not_gt (arc_no_rise d hx h)))
end
end Coverage.Direct
