import Coverage.TrioZero
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem trio_signal_of (Z : type_of% @trio_zero)
    {p q M r : ℕ} {f g u v : ℕ → ℤ}
    (b : ArcBand p q) (hM : 10*M≤q)
    (x : TrioStrip p q M 3 f g) (y : TrioStrip p q M 3 u v)
    (hr : r<q) (he : f r=u r) : ∀ i < q, f i=u i ∧ g i=v i := by
  intro i hi
  obtain ⟨t,_,ht⟩ := b.reach r hr i hi
  have h (n : ℕ) : (arcJump p q)^[n] r<q ∧ f ((arcJump p q)^[n] r)=u ((arcJump p q)^[n] r) := by
    induction n with
    | zero => exact ⟨hr,he⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨arc_lt b ih.1,(Z b hM x y ih.1 ih.2).2⟩
  have ho := (h t).2
  rw [ht] at ho
  exact ⟨ho,(Z b hM x y hi ho).1⟩

theorem trio_signal {p q M r : ℕ} {f g u v : ℕ → ℤ}
    (b : ArcBand p q) (hM : 10*M≤q)
    (x : TrioStrip p q M 3 f g) (y : TrioStrip p q M 3 u v)
    (hr : r<q) (he : f r=u r) : ∀ i < q, f i=u i ∧ g i=v i :=
  trio_signal_of trio_zero b hM x y hr he
end
end Coverage.Direct
