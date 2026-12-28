import Coverage.TrioData
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

structure TrioStrip (p q M n : ℕ) (f g : ℕ → ℤ) : Prop where
  rule : ArcRule p q f g
  bound : ∀ s < q, n≤g s ∧ g s≤2*n
  up : ∀ s < q, p≤q+s → g s≤g (arcJump p q s)
  down : ∀ s < q, q+s<p → g (arcJump p q s)≤g s
  endval : ∀ s < q, p+M≤q+s → g s=n

theorem trio_add {p q M n m : ℕ} {f g u v : ℕ → ℤ}
    (x : TrioStrip p q M n f g) (y : TrioStrip p q M m u v) :
    TrioStrip p q M (n+m) (fun i => f i+u i) (fun i => g i+v i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi;rw [mul_add,x.rule i hi,y.rule i hi];ring
  · intro i hi;have := x.bound i hi;have := y.bound i hi;omega
  · intro i hi hs;exact add_le_add (x.up i hi hs) (y.up i hi hs)
  · intro i hi hs;exact add_le_add (x.down i hi hs) (y.down i hi hs)
  intro i hi hs;rw [x.endval i hi hs,y.endval i hi hs,Nat.cast_add]

theorem trio_cell_of (C : type_of% @sid_column)
    {p q M j : ℕ} {y a : ℕ → ℤ} (b : TrioBoard p q y a) (hM : 10*M≤q) (hj : j<M) :
    TrioStrip p q M 1 (arcShift q j y) (arcShift q j a) := by
  have lo := b.band.low
  have hi := b.band.high
  have hk : 2*q-p+1≤q := by omega
  have hv : j<2*q-p+1 := by omega
  have d := C b.band b.data hk hv
  refine ⟨d.rule,?_,d.step,?_,?_⟩
  · intro r hr;have := d.bit r hr;omega
  · intro r hr hd
    by_cases h : j≤r
    · have hj' : j≤arcJump p q r := by unfold arcJump;split <;> omega
      have he : arcJump p q r-j=arcJump p q (r-j) := by unfold arcJump;split_ifs <;> omega
      simp only [arcShift,arcSc,arcAt,ite_eq_left h,ite_eq_left hj',one_mul,he]
      exact b.down _ (by omega) (by omega)
    rw [sid_col_base (r:=r) b.data hk hv (by omega)]
    exact (d.bit _ (arc_lt b.band hr)).2.1
  intro r hr he
  simp only [arcShift,arcSc,arcAt,ite_eq_left (show j≤r by omega),one_mul,Nat.cast_one]
  exact b.data.high _ (by omega) (by omega)

theorem trio_cell {p q M j : ℕ} {y a : ℕ → ℤ} (b : TrioBoard p q y a)
    (hM : 10*M≤q) (hj : j<M) :
    TrioStrip p q M 1 (arcShift q j y) (arcShift q j a) :=
  trio_cell_of sid_column b hM hj
end
end Coverage.Direct
