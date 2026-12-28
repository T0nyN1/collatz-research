import Coverage.SidBack
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Finset

structure SidSelection (p q t : ℕ) (S U : Finset ℕ) : Prop where
  first : S.card=t
  last : U.card=t
  hot : ∀ i ∈ S, 0 < i ∧ SidHot p q i
  total : ∀ i < 3*t, i ∈ S ∨ i+1 ∈ S ∨ i ∈ U

theorem sid_select_of (B : type_of% @sid_back) {p q : ℕ} (b : ArcBand p q) (t : ℕ) :
    ∃ S U, SidSelection p q t S U := by
  obtain ⟨h₀,h₁,h₂⟩ := B b
  choose f hf hlt hh using h₂
  let g := fun i => f (3*i)
  let S := (range t).image g
  let D := S.image (fun i => i-1)
  have hg : Set.InjOn g ↑(range t) := by
    intro i _ j _ h
    unfold g at h
    have := hf (3*i)
    have := hlt (3*i)
    have := hf (3*j)
    have := hlt (3*j)
    omega
  have hs : S.card=t := (card_image_of_injOn hg).trans (card_range t)
  have ht (i) (hi : i ∈ S) : 0 < i ∧ SidHot p q i ∧ i<3*t := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := hh (3*j)
    rw [mem_range] at hj
    exact ⟨Nat.pos_of_ne_zero (fun he => h₀ (by change g j=0 at he;change SidHot p q (g j) at h;rwa [←he])),h,by unfold g;have := hlt (3*j);omega⟩
  have hd : D.card=t := by
    refine (card_image_of_injOn ?_).trans hs
    intro i hi j hj hij
    have := (ht i hi).1
    have := (ht j hj).1
    dsimp at hij
    omega
  have he : Disjoint S D := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have ha := ht j hj
    apply h₁ _ (ht _ hi).2.1
    rw [show j-1+1=j by omega]
    exact ha.2.1
  have hsub : S ∪ D ⊆ range (3*t) := by
    intro i hi
    rw [mem_range]
    rcases mem_union.mp hi with h|h
    · exact (ht i h).2.2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := ht j hj
    omega
  refine ⟨S,range (3*t) \ (S ∪ D),hs,?_,fun i hi => ⟨(ht i hi).1,(ht i hi).2.1⟩,?_⟩
  · rw [card_sdiff_of_subset hsub,card_range,card_union_of_disjoint he,hs,hd]
    omega
  intro i hi
  by_cases hu : i ∈ S ∪ D
  · rcases mem_union.mp hu with h|h
    · exact Or.inl h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := ht j hj
    exact Or.inr (Or.inl (by rwa [show j-1+1=j by omega]))
  exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_range.mpr hi,hu⟩))

theorem sid_select {p q : ℕ} (b : ArcBand p q) (t : ℕ) :
    ∃ S U, SidSelection p q t S U :=
  sid_select_of sid_back b t
end
end Coverage.Direct
