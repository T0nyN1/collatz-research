import Coverage.SidSum
namespace Coverage.GcdAttack.Trio
open Finset
noncomputable section

/-- The starts of double true bits wholly inside the given prefix. -/
def doubleStarts (g : ℕ → Bool) (t : ℕ) : Finset ℕ :=
  (range (t-1)).filter (fun i => g i=true ∧ g (i+1)=true)

def trueSites (g : ℕ → Bool) (t : ℕ) : Finset ℕ :=
  (range t).filter (fun i => g i=true)

private theorem trio_filter_last (P : ℕ → Prop) [DecidablePred P] (i : ℕ) :
    ((range (i+1)).filter P).card = ((range i).filter P).card + if P i then 1 else 0 := by
  have he : i ∉ (range i).filter P := by simp
  rw [range_add_one,filter_insert]
  split
  · exact card_insert_of_notMem he
  simp

theorem trio_ends (g : ℕ → Bool) (hn : ∀ i, g i=false → g (i+1)=true) (r : ℕ) :
    (doubleStarts g (r+1)).card + (r+1) + 1 =
      2*(trueSites g (r+1)).card + (if g 0=false then 1 else 0) +
        (if g r=false then 1 else 0) := by
  induction r with
  | zero =>
    unfold doubleStarts trueSites
    rw [trio_filter_last _ 0]
    cases h : g 0 <;> simp
  | succ r ih =>
    simp only [doubleStarts,trueSites,Nat.add_sub_cancel] at ih ⊢
    rw [trio_filter_last _ r,trio_filter_last _ (r+1)]
    have he := hn r
    cases hr : g r <;> cases hs : g (r+1) <;> simp [hr,hs] at he ih ⊢ <;> omega

theorem trio_double_bounds (g : ℕ → Bool) (hn : ∀ i, g i=false → g (i+1)=true) (t : ℕ) :
    2*(trueSites g t).card ≤ (doubleStarts g t).card+t+1 ∧
    (doubleStarts g t).card+t ≤ 2*(trueSites g t).card+1 := by
  cases t with
  | zero => simp [doubleStarts,trueSites]
  | succ t =>
    have he := trio_ends g hn t
    split_ifs at he <;> omega

theorem trio_double_set (g : ℕ → Bool)
    (hh : ∀ i, g i=true → g (i+1)=true → g (i+2)=false) (t : ℕ) :
    let B := doubleStarts g t
    let P := B ∪ B.image Nat.succ
    P ⊆ trueSites g t ∧ P.card=2*B.card := by
  intro B P
  have memB {i : ℕ} (h : i ∈ B) : i+1<t ∧ g i=true ∧ g (i+1)=true := by
    obtain ⟨hi,ht⟩ := mem_filter.mp h
    have := mem_range.mp hi
    exact ⟨by omega,ht⟩
  have hd : Disjoint B (B.image Nat.succ) := by
    rw [disjoint_left]
    intro i hi he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have hm := hh j (memB hj).2.1 (memB hj).2.2
    have hv : g (j+2)=true := (memB hi).2.2
    rw [hv] at hm
    contradiction
  constructor
  · intro i hi
    apply mem_filter.mpr
    rcases mem_union.mp hi with ha|ha
    · have := memB ha
      exact ⟨mem_range.mpr (by omega),this.2.1⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact ⟨mem_range.mpr (memB hj).1,(memB hj).2.2⟩
  · unfold P
    rw [card_union_of_disjoint hd,card_image_of_injective _ Nat.succ_injective,two_mul]

private theorem trio_enum {A : Finset ℕ} {n : ℕ} (ha : A.card=n) :
    ∃ a : Fin n → ℕ, (∀ i, a i ∈ A) ∧ ∀ i ∈ A, ∃ j, a j=i := by
  let e := equivFinOfCardEq ha
  refine ⟨fun i => (e.symm i).val,fun i => (e.symm i).property,?_⟩
  intro i hi
  exact ⟨e ⟨i,hi⟩,congrArg Subtype.val (e.symm_apply_apply ⟨i,hi⟩)⟩

theorem trio_split {t D s : ℕ} (g : ℕ → Bool)
    (hn : ∀ i, g i=false → g (i+1)=true)
    (hh : ∀ i, g i=true → g (i+1)=true → g (i+2)=false)
    (hd : ((Finset.range t).filter (fun i => g i=true)).card=D) (hs : s+3*D+2≤2*t) :
    ∃ (u v : ℕ) (a : Fin u → ℕ) (b : Fin v → ℕ) (c : Fin s → ℕ),
      u+s+2*v=D ∧ 2*D≤v+t+1 ∧ (∀ i, b i<t ∧ g (b i)=true) ∧
      ∀ i<t, g i=true → (∃ j, a j=i) ∨ (∃ j, b j=i) ∨
        (∃ j, b j+1=i) ∨ (∃ j, c j=i) := by
  let B := doubleStarts g t
  let T := trueSites g t
  let P := B ∪ B.image Nat.succ
  let U := T \ P
  have ht : T.card=D := hd
  have hb : 2*T.card ≤ B.card+t+1 ∧ B.card+t ≤ 2*T.card+1 := trio_double_bounds g hn t
  have hp : P ⊆ T ∧ P.card=2*B.card := trio_double_set g hh t
  have hu : U.card+P.card=T.card := card_sdiff_add_card_eq_card hp.1
  obtain ⟨C,hc,hcs⟩ := exists_subset_card_eq (show s ≤ U.card by omega)
  let A := U \ C
  have ha : A.card+C.card=U.card := card_sdiff_add_card_eq_card hc
  obtain ⟨a,_,hA⟩ := trio_enum (rfl : A.card=A.card)
  obtain ⟨b,hb',hB⟩ := trio_enum (rfl : B.card=B.card)
  obtain ⟨c,_,hC⟩ := trio_enum hcs
  refine ⟨A.card,B.card,a,b,c,by omega,by omega,?_,?_⟩
  · intro i
    have hm : b i ∈ T := hp.1 (mem_union.mpr (.inl (hb' i)))
    exact ⟨mem_range.mp (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  intro i hi hg
  by_cases h : i ∈ P
  · rcases mem_union.mp h with h|h
    · exact Or.inr (Or.inl (hB _ h))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨k,hk⟩ := hB _ hj
    exact Or.inr (Or.inr (Or.inl ⟨k,by rw [hk]⟩))
  have hm : i ∈ U := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi,hg⟩,h⟩
  by_cases hh' : i ∈ C
  · exact Or.inr (Or.inr (Or.inr (hC _ hh')))
  exact Or.inl (hA _ (mem_sdiff.mpr ⟨hm,hh'⟩))

end
end Coverage.GcdAttack.Trio
