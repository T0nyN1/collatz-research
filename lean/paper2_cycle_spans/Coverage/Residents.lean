import Coverage.Competitor
namespace Coverage.Guard
open Collatz InverseBudget InverseOpt FirstMerge Finset

theorem unit_two (L : ℕ) : 2^L%3=1 ∨ 2^L%3=2 := by
  induction L with
  | zero => decide
  | succ L ih => rw [pow_succ];omega

theorem residents (L J : ℕ) (hJ : 0<J) :
    ∃ R : Finset ℕ, 3*R.card=3^J ∧ ∀ q ∈ R, span J q ∧ 3∣start L q := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  let f := fun i : ℕ => 16*3^(j+1)+3*i+2^L%3
  have hi : Function.Injective f := by
    intro a b h
    unfold f at h
    omega
  refine ⟨(range (3^j)).image f,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_range,pow_succ']
  intro q hq
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hq
  have hl := mem_range.mp hi'
  have hs : span (j+1) (f i) := by unfold span f;rw [pow_succ];omega
  refine ⟨hs,?_⟩
  have hm : f i%3=2^L%3 := by unfold f;rw [pow_succ];omega
  have hp : (2^L*f i)%3=1 := by
    rw [Nat.mul_mod,hm]
    rcases unit_two L with e | e <;> rw [e]
  unfold start
  omega

theorem late_count (H : type_of% @late_scale) {R : Finset ℕ} {L b : ℕ}
    (hb : 16*(L+15)≤b)
    (hr : ∀ q ∈ R, span (5*b) q ∧ Late L b (finish L q)) :
    54*R.card ≤ 3^(5*b) := by
  have hi : Set.InjOn (finish L) ↑R := by
    intro q hq r hr' he
    have h1 := finish_eq L (span_pos (hr q hq).1)
    have h2 := finish_eq L (span_pos (hr r hr').1)
    rw [he,h2] at h1
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) h1).symm
  rw [←card_image_of_injOn hi]
  apply H hb
  intro y hy
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨hs,hh⟩ := hr q hq
  refine ⟨?_,hh⟩
  have hc := Nat.mul_lt_mul_of_pos_left ((hs.2).trans_le
    (Nat.mul_le_mul_right (3^(5*b)) (by decide : 17≤21))) (by positivity : 0<3^L)
  rw [mul_left_comm,←mul_assoc] at hc
  exact (Nat.sub_le _ _).trans_lt hc

theorem survivors (S : type_of% @short_loss) (H : type_of% @late_scale)
    (C : type_of% @competitor) {L b : ℕ} (hL : 0<L) (hb : 16*(L+15)≤b) :
    ∃ G : Finset ℕ, 3^(5*b) ≤ 54*G.card ∧
      ∀ q ∈ G, span (5*b) q ∧ 3∣start L q ∧ ¬Rival L (5*b) q := by
  classical
  obtain ⟨R,hr,hs⟩ := residents L (5*b) (by omega)
  let P := Rival L (5*b)
  let U := Via L (5*b) (5*b)
  let B := R.filter P
  let A := B.filter U
  let D := B.filter (fun q => ¬U q)
  let G := R.filter (fun q => ¬P q)
  have ha : 27*A.card ≤ 8*3^(5*b) :=
    S (D:=5*b) hL (fun _ hq => (mem_filter.mp hq).2)
  have hd := late_count H (R:=D) hb (by
    intro q hq
    obtain ⟨hq,hv⟩ := mem_filter.mp hq
    obtain ⟨hq,hp⟩ := mem_filter.mp hq
    obtain ⟨hq,hm⟩ := hs q hq
    exact ⟨hq,(C hL hq hm hp).resolve_left hv⟩)
  have h1 : A.card+D.card=B.card := card_filter_add_card_filter_not _
  have h2 : B.card+G.card=R.card := card_filter_add_card_filter_not _
  refine ⟨G,by omega,?_⟩
  intro q hq
  obtain ⟨hq,hn⟩ := mem_filter.mp hq
  exact ⟨(hs q hq).1,(hs q hq).2,hn⟩

end Coverage.Guard
