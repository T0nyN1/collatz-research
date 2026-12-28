import Coverage.TrioTriple
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

structure TrioPath (p q M t : ℕ) (r : ℕ → ℕ) : Prop where
  valid : ∀ i, r i < q
  step : ∀ i, r (i+1)=arcJump p q (r i)
  quiet : ∀ i<t, p ≤ q+r i → p+M ≤ q+r i

theorem trio_jump_unique {p q u v : ℕ} (b : ArcBand p q) (hu : u<q) (hv : v<q)
    (h : arcJump p q u=arcJump p q v) : u=v := by
  have := b.high
  unfold arcJump at h
  split_ifs at h <;> omega

theorem trio_quiet {p q M t : ℕ} (b : ArcBand p q) (ht : t*M<q) :
    ∃ r, TrioPath p q M t r := by
  let f := fun (i : ℕ) => (arcJump p q)^[i]
  have hv (i j : ℕ) (hj : j<q) : f i j<q := by
    unfold f
    induction i with
    | zero => exact hj
    | succ i ih => rw [Function.iterate_succ_apply'];exact arc_lt b ih
  have hinj (i u v : ℕ) (hu : u<q) (hw : v<q) (h : f i u=f i v) : u=v := by
    unfold f at h
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
      exact ih (trio_jump_unique b (hv i _ hu) (hv i _ hw) h)
  let bad := fun i => (range q).filter (fun j => p≤q+f i j ∧ q+f i j<p+M)
  have card (i) : (bad i).card≤M := by
    rw [←card_range M]
    apply card_le_card_of_injOn (fun j => q+f i j-p)
    · intro j hj
      have := (mem_filter.mp hj).2
      exact mem_range.mpr (show q+f i j-p<M by omega)
    intro u hu v hw h
    change q+f i u-p=q+f i v-p at h
    have ha := (mem_filter.mp hu).2
    have hb := (mem_filter.mp hw).2
    exact hinj i _ _ (mem_range.mp (mem_filter.mp hu).1)
      (mem_range.mp (mem_filter.mp hw).1) (by omega)
  have hsmall : ((range t).biUnion bad).card<q := by
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_sum (fun i _ => card i))
    simpa using ht
  have hsub : ¬ range q ⊆ (range t).biUnion bad := by
    intro hu
    have he := card_le_card hu
    rw [card_range] at he
    omega
  obtain ⟨j,hj,hw⟩ := not_subset.mp hsub
  refine ⟨fun i => f i j,fun i => hv i j (mem_range.mp hj),
    fun i => Function.iterate_succ_apply' _ i j,?_⟩
  intro i hi hp
  by_contra! hn
  exact hw (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hj,hp,hn⟩⟩)
end
end Coverage.Direct
