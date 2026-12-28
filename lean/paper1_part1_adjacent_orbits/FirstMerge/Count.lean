import FirstMerge.Branch
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace FirstMerge
open Collatz InverseOpt InverseBudget Finset

/-- One arbitrary alternative arrival per selected edge. -/
def Family (x : ℕ) (I : Finset ℕ) (A E : ℕ → ℕ) :=
  ∀ i ∈ I, Branch x i (A i) (E i)

variable {x : ℕ} {I J : Finset ℕ} {A E : ℕ → ℕ}

theorem Family.sub (h : Family x I A E) (s : J ⊆ I) : Family x J A E :=
  fun i hi => h i (s hi)

theorem Family.unique (h : Family x I A E) (inj : Fresh x) : Set.InjOn A ↑I := by
  intro i hi j hj e
  exact no_shared (h _ hi) (h _ hj) inj (Nat.zero_le _) (Nat.zero_le _) e

theorem Family.bucket (h : Family x I A E) (inj : Fresh x)
    (n b : ℕ) (small : ∀ i ∈ I, A i<32^n)
    (tag : ∀ i ∈ I, min (E i) (5*n)=b) :
    I.card ≤ 29^n+2*27^n := by
  have sep : Set.InjOn (F (5*n)) ↑(I.image A) := by
    intro a ha z hz eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have same := distinguish (h i hi) (h j hj) inj
      ((tag i hi).trans (tag j hj).symm) eq
    rw [same]
  rw [←card_image_of_injOn (h.unique inj)]
  apply packing_at _ n sep
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact small _ hi

theorem Family.count (h : Family x I A E) (inj : Fresh x)
    (n : ℕ) (small : ∀ i ∈ I, A i<32^n) :
    I.card ≤ (5*n+1)*(29^n+2*27^n) := by
  let S := fun b => I.filter (fun i => min (E i) (5*n)=b)
  have cover : I ⊆ (range (5*n+1)).biUnion S := by
    intro i hi
    exact mem_biUnion.mpr ⟨min (E i) (5*n),mem_range.mpr (by omega),mem_filter.mpr ⟨hi,rfl⟩⟩
  calc
    _ ≤ ∑ b ∈ range (5*n+1), (S b).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _b ∈ range (5*n+1), (29^n+2*27^n) := by
      apply sum_le_sum
      intro b _
      exact (h.sub (filter_subset _ _)).bucket inj n b
        (fun i hi => small i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
    _ = _ := by simp

theorem absorb (n : ℕ) : (5*n+1)*(29^n+2*27^n) ≤ 438*30^n := by
  have h : n*29^n≤29*30^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h := Nat.pow_le_pow_left (by decide : 29≤30) n
      rw [pow_succ,pow_succ]; nlinarith
  have l := Nat.pow_le_pow_left (by decide : 27≤29) n
  have u := Nat.pow_le_pow_left (by decide : 29≤30) n
  nlinarith [Nat.mul_le_mul_left n l]

def ratio : ℚ := 30/32

theorem Family.tail (h : Family x I A E) (inj : Fresh x)
    (n t : ℕ) (lo : ∀ i ∈ I, 32^n≤A i) (hi : ∀ i ∈ I, A i<32^(n+t)) :
    ∑ i ∈ I, cost (A i) ≤ 210240*ratio^n := by
  induction t generalizing n I with
  | zero =>
    have e : I=∅ := eq_empty_of_forall_notMem (fun i u => (hi _ u).not_ge (lo i u))
    rw [e,sum_empty]; unfold ratio; positivity
  | succ t ih =>
    let P := fun i => A i<32^(n+1)
    let L := I.filter P
    let R := I.filter (fun i => ¬P i)
    have card := ((h.sub (show L ⊆ I from filter_subset _ _)).count inj (n+1)
      (fun i hi => (mem_filter.mp hi).2)).trans (absorb _)
    have shell : ∑ i ∈ L, cost (A i) ≤ 13140*ratio^n := by
      calc
        _ ≤ ∑ _i ∈ L, (1:ℚ)/32^n := by
          apply sum_le_sum
          intro i hi
          exact one_div_le_one_div_of_le (by positivity)
            (show (32:ℚ)^n≤A i by exact_mod_cast lo i (mem_filter.mp hi).1)
        _ = (L.card:ℚ)*(1/32^n) := by simp
        _ ≤ ((438:ℚ)*30^(n+1))*(1/32^n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
        _ = _ := by unfold ratio; rw [div_pow,pow_succ]; ring
    have top := ih (I:=R) (h.sub (filter_subset _ _)) (n+1)
      (fun i u => le_of_not_gt (mem_filter.mp u).2)
      (fun i u => by rw [show n+1+t=n+t.succ by omega]; exact hi i (mem_filter.mp u).1)
    rw [←sum_filter_add_sum_filter_not I P]
    apply (add_le_add shell top).trans
    rw [pow_succ]; unfold ratio; linarith

theorem Family.budget (h : Family x I A E) (inj : Fresh x) (p : 0<x) :
    ∑ i ∈ I, cost (A i) ≤ 210240 := by
  have cap (i : ℕ) (hi : i∈I) : A i<32^(0+I.sup A) := by
    rw [zero_add]
    exact (le_sup (f:=A) hi).trans_lt (Nat.lt_pow_self (by decide : 1<32))
  simpa using h.tail inj 0 (I.sup A) (fun i hi => by
    rw [pow_zero]; exact (h i hi).positive p) cap

#print axioms Family.count
#print axioms Family.tail
#print axioms Family.budget
end FirstMerge
