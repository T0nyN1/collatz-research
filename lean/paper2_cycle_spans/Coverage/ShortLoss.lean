import Coverage.ShortEntry
namespace Coverage.Guard
open Collatz InverseBudget InverseOpt FirstMerge Finset

def Via (L J D q : ℕ) := ∃ d, 0<d ∧ d≤D ∧
  ∃ u, 1<u ∧ u≤2^d ∧ u%2=1 ∧ Entry L J d u q

theorem one_level (E : type_of% @short_entry) {L J D : ℕ} {S : Finset ℕ}
    (hL : 0<L) (h : ∀ q ∈ S, ∃ u, 1<u ∧ u≤2^(D+1) ∧ u%2=1 ∧ Entry L J (D+1) u q) :
    9*4^(D+1)*S.card ≤ (2^D-1)*(16*3^J) := by
  classical
  let R := Ico 1 (2^D)
  let c := fun i => S.filter (Entry L J (D+1) (2*i+1))
  have he : S ⊆ R.biUnion c := by
    intro q hq
    obtain ⟨u,h1,h2,ho,hu⟩ := h q hq
    rw [pow_succ] at h2
    refine mem_biUnion.mpr ⟨u/2,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨hq,?_⟩⟩
    rw [show 2*(u/2)+1=u by omega]
    exact hu
  have hi : ∀ i ∈ R, 9*4^(D+1)*(c i).card ≤ 16*3^J := by
    intro i hi
    have h' := (mem_Ico.mp hi).2
    exact E (u:=2*i+1) hL (by rw [pow_succ];omega) (fun _ hx => (mem_filter.mp hx).2)
  calc
    _ ≤ 9*4^(D+1)*(∑ i ∈ R, (c i).card) :=
      Nat.mul_le_mul_left _ ((card_le_card he).trans card_biUnion_le)
    _ = ∑ i ∈ R, 9*4^(D+1)*(c i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _i ∈ R, 16*3^J := sum_le_sum hi
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Ico]

theorem level_sum (E : type_of% @short_entry) {L J D : ℕ} {S : Finset ℕ}
    (hL : 0<L) (h : ∀ q ∈ S, Via L J D q) :
    27*4^D*S.card + 24*2^D*3^J ≤ 8*4^D*3^J + 16*3^J := by
  classical
  induction D generalizing S with
  | zero =>
    have he : S=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro q hq
      obtain ⟨_,h1,h2,_⟩ := h q hq
      omega)
    simp only [he,card_empty,mul_zero,pow_zero]
    omega
  | succ D ih =>
    let A := S.filter (Via L J D)
    let B := S.filter (fun q => ¬Via L J D q)
    have ha := ih (S:=A) (fun _ hq => (mem_filter.mp hq).2)
    have hb := one_level E (L:=L) (J:=J) (D:=D) (S:=B) hL (by
      intro q hq
      obtain ⟨hq,hn⟩ := mem_filter.mp hq
      obtain ⟨d,hd,he,hh⟩ := h q hq
      have hx : d=D+1 := by
        by_contra hne
        exact hn ⟨d,hd,by omega,hh⟩
      exact hx ▸ hh)
    have he : A.card+B.card=S.card := card_filter_add_card_filter_not _
    have hp : 1≤2^D := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ 4] at hb
    have hw := congrArg (fun r : ℕ => r*(16*3^J)) (Nat.sub_add_cancel hp)
    change (2^D-1+1)*(16*3^J) = 2^D*(16*3^J) at hw
    rw [← he,pow_succ 4,pow_succ 2]
    linarith only [ha,hb,hw]

theorem short_loss_of (E : type_of% @short_entry) :
    ∀ {S : Finset ℕ} {L J D : ℕ}, 0<L → (∀ q ∈ S, Via L J D q) →
      27*S.card ≤ 8*3^J := by
  intro S L J D hL h
  have ht := level_sum E hL h
  have hp := Nat.mul_le_mul_right (3^J) (Nat.one_le_pow D 2 (by decide))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<4^D)
  linarith only [ht,hp,Nat.zero_le (3^J)]

theorem short_loss {S : Finset ℕ} {L J D : ℕ} (hL : 0<L) (h : ∀ q ∈ S, Via L J D q) :
    27*S.card ≤ 8*3^J := short_loss_of short_entry hL h

end Coverage.Guard
