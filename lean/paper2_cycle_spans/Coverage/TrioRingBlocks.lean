import Coverage.TrioRingWord
namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

structure RingFive (u v : ℕ) : Prop where
  hit : F 8 u=v
  weight : odds 8 u=5
  line : 256*v=243*u+251

structure RingSeven (u v : ℕ) : Prop where
  hit : F 11 u=v
  weight : odds 11 u=7
  line : ∃ b, 2048*v=2187*u+ringLong b

theorem ring_no_sevens {x a b c : ℕ} (ha : RingDoor x a) (hc : RingDoor x c)
    (h₁ : RingSeven a b) (h₂ : RingSeven b c) : False := by
  obtain ⟨u,hu⟩ := h₁.line
  obtain ⟨v,hv⟩ := h₂.line
  have := ha.low
  have := hc.high
  omega

theorem ring_no_fives {x a b c d : ℕ} (hx : 196608≤x)
    (ha : RingDoor x a) (hd : RingDoor x d)
    (h₁ : RingFive a b) (h₂ : RingFive b c) (h₃ : RingFive c d) : False := by
  linarith only [ha.high,hd.low,h₁.line,h₂.line,h₃.line,hx]

theorem ring_join_two {a b c : ℕ} (h₁ : RingSeven a b) (h₂ : RingFive b c) :
    ∃ v, RingStep v a c := by
  obtain ⟨u,hu⟩ := h₁.line
  refine ⟨(u,false),?_,?_,?_⟩
  · change F (11+8) a=c
    rw [addF,h₁.hit,h₂.hit]
  · change odds (11+8) a=12
    rw [odds_add,h₁.hit,h₁.weight,h₂.weight]
  change 2^19*c=3^12*a+(243*ringLong u+2048*251)
  have := h₂.line
  omega

theorem ring_join_three {a b c d : ℕ} (h₁ : RingSeven a b)
    (h₂ : RingFive b c) (h₃ : RingFive c d) : ∃ v, RingStep v a d := by
  obtain ⟨u,hu⟩ := h₁.line
  refine ⟨(u,true),?_,?_,?_⟩
  · change F (11+(8+8)) a=d
    rw [addF,h₁.hit,addF,h₂.hit,h₃.hit]
  · change odds (11+(8+8)) a=17
    rw [odds_add,h₁.hit,h₁.weight,odds_add,h₂.hit,h₂.weight,h₃.weight]
  change 2^27*d=3^17*a+(243*(243*ringLong u+2048*251)+2^19*251)
  have := h₂.line
  have := h₃.line
  omega

theorem ring_short_blocks_of (Arg0 : type_of% @ring_no_fives) (Arg1 : type_of% @ring_no_sevens) (Arg2 : type_of% @ring_join_three) (Arg3 : type_of% @ring_join_two) (Arg4 : type_of% @ring_short_stop) {x h K M : ℕ} (hx : 196608≤x) (hu : x≤3^(4+12*h))
    (hm : ∀ k<h,3^(4+12*k)<x) (hk : 6^h+h≤K) (y : ℕ → ℕ)
    (hlen : 27*K+40≤M) (hd : ∀ i≤3*K+3, RingDoor x (y i))
    (hw : ∀ i≤3*K+3, ∀ t, odds t (y i)+9*i+12≤M → F t (y i)%2=1 → x≤F t (y i))
    (hs : ∀ i<3*K+3, RingFive (y i) (y (i+1)) ∨ RingSeven (y i) (y (i+1))) : False := by
  have long (i : ℕ) (hi : i≤3*K) : RingFive (y i) (y (i+1)) → RingFive (y (i+1)) (y (i+2)) →
      RingSeven (y (i+2)) (y (i+3)) := by
    intro a b
    exact (hs (i+2) (by omega)).resolve_left
      (Arg0 hx (hd _ (by omega)) (hd _ (by omega)) a b)
  let P := fun i a => ∃ j, j≤3*i+2 ∧ RingSeven (y j) (y (j+1)) ∧ a=y j
  let R := fun a b c => RingStep c a b
  have start : ∃ a, P 0 a := by
    rcases hs 0 (by omega) with a|a
    · rcases hs 1 (by omega) with b|b
      · exact ⟨_,2,by omega,long 0 (by omega) a b,rfl⟩
      exact ⟨_,1,by omega,b,rfl⟩
    exact ⟨_,0,by omega,a,rfl⟩
  have move : ∀ i<K, ∀ a, P i a → ∃ b c, P (i+1) b ∧ R a b c := by
    rintro i hi _ ⟨j,hj,hv,rfl⟩
    have ha := (hs (j+1) (by omega)).resolve_right
      (Arg1 (hd _ (by omega)) (hd _ (by omega)) hv)
    rcases hs (j+2) (by omega) with hb|hb
    · obtain ⟨v,hv'⟩ := Arg2 hv ha hb
      exact ⟨_,v,⟨j+3,by omega,long (j+1) (by omega) ha hb,rfl⟩,hv'⟩
    obtain ⟨v,hv'⟩ := Arg3 hv ha
    exact ⟨_,v,⟨j+2,by omega,hb,rfl⟩,hv'⟩
  obtain ⟨u,w,h₁,h₂⟩ := ring_take P R start move
  refine Arg4 (y:=u) (w:=w) hx ?_ h₂ hu hm hk hlen ?_
  · intro i hi
    obtain ⟨j,hj,_,he⟩ := h₁ i hi
    rw [he]
    exact hd j (by omega)
  intro i hi t ht
  obtain ⟨j,hj,_,he⟩ := h₁ i hi
  rw [he] at ht ⊢
  exact hw j (by omega) t (by omega)

theorem ring_short_blocks {x h K M : ℕ} (hx : 196608≤x) (hu : x≤3^(4+12*h))
    (hm : ∀ k<h,3^(4+12*k)<x) (hk : 6^h+h≤K) (y : ℕ → ℕ)
    (hlen : 27*K+40≤M) (hd : ∀ i≤3*K+3, RingDoor x (y i))
    (hw : ∀ i≤3*K+3, ∀ t, odds t (y i)+9*i+12≤M → F t (y i)%2=1 → x≤F t (y i))
    (hs : ∀ i<3*K+3, RingFive (y i) (y (i+1)) ∨ RingSeven (y i) (y (i+1))) : False :=
  ring_short_blocks_of ring_no_fives ring_no_sevens ring_join_three ring_join_two ring_short_stop hx hu hm hk y hlen hd hw hs

end
end Coverage.GcdAttack.Trio
