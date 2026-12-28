import Coverage.CrossShape
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def crossH (x p q i : ℕ) : ℤ := (q:ℤ)*arcTick x i-(p:ℤ)*i

theorem cross_period {x p q : ℕ} (c : ArcClock x p q) :
    Function.Periodic (crossH x p q) q := by
  intro i
  unfold crossH
  rw [c.jump]
  push_cast
  ring

theorem cross_three {x p q L A i c : ℕ} (d : ArcClock x p q) (h : CrossTail x L A i 3 c) :
    c=1 ∧ arcTick x (i+L+2)=arcTick x i+A ∧ arcOdd x (i+L+2)=9*arcOdd x i+2 := by
  have hc : c=1 := by
    have := h.small
    have := h.odd
    omega
  have h₁ := d.update (i+L)
  rw [h.step,hc] at h₁
  obtain ⟨ha,hu⟩ := cross_odd_unique (d.odd (i+L+1))
    (show (6*arcOdd x i+1)%2=1 by omega)
    (show 2^arcLen x (i+L)*arcOdd x (i+L+1) = 2^2*(6*arcOdd x i+1) by omega)
  have h₂ := d.update (i+L+1)
  rw [hu,show i+L+1+1=i+L+2 by rfl] at h₂
  obtain ⟨hb,hv⟩ := cross_odd_unique (d.odd (i+L+2))
    (show (9*arcOdd x i+2)%2=1 by have := d.odd i; omega)
    (show 2^arcLen x (i+L+1)*arcOdd x (i+L+2) = 2^1*(9*arcOdd x i+2) by omega)
  refine ⟨hc,?_,hv⟩
  unfold arcLen at ha hb
  rw [show i+L+1+1=i+L+2 by rfl] at hb
  have := h.tick
  omega

theorem cross_span_of (S : type_of% @cross_shape) (C : type_of% @arc_ticks)
    (T0 : type_of% @arc_turn) {x p q L A i : ℕ}
    (l : ArcLoop x p q) (ha : q*A=p*L) (hs : CrossSwap x L A i) :
    (∃ c, CrossTail x L A i 3 c ∧
      crossH x p q i=crossH x p q (i+L+2)+2*p ∧ arcOdd x (i+L+2)=9*arcOdd x i+2) ∨
    (crossH x p q (i+L)+2*p < crossH x p q i ∧ 9*arcOdd x i+2 ≤ arcOdd x (i+L)) := by
  obtain ⟨h,c,ht⟩ := S l hs
  have d := C l
  have ha' : (q:ℤ)*A=(p:ℤ)*L := by exact_mod_cast ha
  by_cases hh : h=3
  · subst h
    obtain ⟨_,he,hu⟩ := cross_three d ht
    refine Or.inl ⟨c,ht,?_,hu⟩
    unfold crossH
    rw [he]
    push_cast
    linarith only [ha']
  have h4 : 4 ≤ h := by have := ht.big; omega
  right
  constructor
  · obtain ⟨_,_,hk,_⟩ := T0 l.bad l.pos l.back l.count
    have hl : 2*(p:ℤ)<4*(q:ℤ) := by exact_mod_cast (show 2*p<4*q by omega)
    have he : (4:ℤ)+(arcTick x (i+L):ℤ) ≤ (arcTick x i:ℤ)+A := by
      exact_mod_cast (show 4+arcTick x (i+L) ≤ arcTick x i+A by have := ht.tick; omega)
    unfold crossH
    push_cast
    linarith only [ha',hl,mul_le_mul_of_nonneg_left he (Int.natCast_nonneg q)]
  have hh' : 2^4 ≤ (2:ℕ)^h := Nat.pow_le_pow_right (by decide) h4
  have := Nat.mul_le_mul_right (arcOdd x i) hh'
  have := d.pos i
  rw [ht.step]
  omega

theorem cross_span {x p q L A i : ℕ} (l : ArcLoop x p q) (ha : q*A=p*L)
    (hs : CrossSwap x L A i) :
    (∃ c, CrossTail x L A i 3 c ∧
      crossH x p q i=crossH x p q (i+L+2)+2*p ∧ arcOdd x (i+L+2)=9*arcOdd x i+2) ∨
    (crossH x p q (i+L)+2*p < crossH x p q i ∧ 9*arcOdd x i+2 ≤ arcOdd x (i+L)) :=
  cross_span_of cross_shape arc_ticks arc_turn l ha hs
end
end Coverage.Direct
