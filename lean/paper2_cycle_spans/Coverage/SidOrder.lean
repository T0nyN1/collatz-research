import Coverage.SidLift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Finset

theorem sid_strict {p q k i j : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ}
    (d : SidTrace p q k r y a) (hr : r i=r j) (hy : y i<y j) (t : ℕ) :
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

theorem sid_no_rise {p q k i j : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ}
    (d : SidTrace p q k r y a) (hi : i<q) (hr : r i=r j) : ¬y i<y j := by
  intro h
  let m := j+q-i
  have he : i+m=j+q := by unfold m;omega
  have h1 : r i=r (i+m) := by rw [he,d.rp j,hr]
  have h2 : y i<y (i+m) := by rw [he,d.yp j]; exact h
  have hm (t : ℕ) : y i+t ≤ y (i+t*m) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hs := (sid_strict d h1 h2 (t*m)).2
      rw [show i+m+t*m=i+(t+1)*m by ring] at hs
      push_cast
      omega
  have ht := hm q
  have hp : y (i+q*m)=y i := by
    rw [mul_comm q m]
    simpa using d.yp.nat_mul m i
  rw [hp] at ht
  omega

theorem sid_order {p q k : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ}
    (d : SidTrace p q k r y a) :
    Set.InjOn r (range q : Finset ℕ) := by
  intro i hi j hj h
  have hx := mem_range.mp hi
  have hz := mem_range.mp hj
  exact d.unique i hx j hz
    (le_antisymm (le_of_not_gt (sid_no_rise d hz h.symm)) (le_of_not_gt (sid_no_rise d hx h)))
end
end Coverage.Direct
