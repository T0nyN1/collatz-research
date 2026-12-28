import Coverage.TrioRingBlocks
import Coverage.Shift
namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem ring_path_upper {a : ℕ} (p : ℕ)
    (ha : ∀ i<p, F i a%2=1 → 196608≤F i a) :
    100^odds p a*2^p*F p a≤303^odds p a*a := by
  induction p with
  | zero => simp [F,odds]
  | succ t ih =>
    have hv := ha t (by omega)
    have ih' := ih (fun i hi => ha i (by omega))
    have he : 100^(F t a%2)*2*T (F t a) ≤ 303^(F t a%2)*F t a := by
      rcases Nat.mod_two_eq_zero_or_one (F t a) with h|h <;>
        rw [h] <;> norm_num [T] <;> split_ifs <;> omega
    rw [odds,addF t 1]
    change 100^(odds t a+F t a%2)*2^(t+1)*T (F t a)≤303^(odds t a+F t a%2)*a
    rw [pow_add,pow_succ 2 t,pow_add]
    linarith only [Nat.mul_le_mul_left (100^odds t a*2^t) he,
      Nat.mul_le_mul_left (303^(F t a%2)) ih']

theorem ring_path_cases :
    ∀ (k : Fin 10) (u : Fin 28), 0<k.val →
      8*3^k.val<9*2^u.val → 8*100^k.val*2^u.val<9*303^k.val →
      (k.val=5 ∧ u.val=8) ∨ (k.val=7 ∧ u.val=11) := by decide

theorem ring_distance {x a b p q : ℕ} (ha : RingDoor x a) (hb : RingDoor x b)
    (hw : ∀ i<p, F i a%2=1 → 196608≤F i a)
    (hf : F p a=b) (ho : odds p a=q) (hq : 0<q) (hq' : q≤9) :
    (q=5 ∧ p=8) ∨ (q=7 ∧ p=11) := by
  have hu := ring_path_upper p hw
  have hl : 3^odds p a*a≤2^p*F p a := by
    change _≤2^p*orbit T p a
    rw [Coverage.expansion]
    omega
  rw [hf,ho] at hu hl
  have h₁ : 8*a<9*b := by have := ha.high;have := hb.low;omega
  have h₂ : 8*b<9*a := by have := hb.high;have := ha.low;omega
  have h₃ : 8*3^q<9*2^p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a)
    linarith only [hl,Nat.mul_lt_mul_of_pos_left h₂ (show 0<(2:ℕ)^p by positivity)]
  have h₄ : 8*100^q*2^p<9*303^q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    linarith only [hu,Nat.mul_lt_mul_of_pos_left h₁ (show 0<(303:ℕ)^q by positivity)]
  have hp : p<28 := by
    by_contra! h
    have h₅ : 8*2^p<9*4^q := by
      apply Nat.lt_of_mul_lt_mul_left (a:=100^q)
      have hm := Nat.pow_le_pow_left (show 303≤100*4 by decide) q
      rw [mul_pow] at hm
      linarith only [hm,h₄]
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    have := Nat.pow_le_pow_right (by decide : 0<4) hq'
    omega
  exact ring_path_cases ⟨q,by omega⟩ ⟨p,hp⟩ hq h₃ h₄

theorem ring_four_line {a : ℕ} (ha : a%2=1) (ho : odds 4 a=3) :
    16*F 4 a=27*a+19 ∨ 16*F 4 a=27*a+23 ∨ 16*F 4 a=27*a+29 := by
  rw [show 4=3+1 by decide,odds_first,show 3=2+1 by decide,odds_first,
    show 2=1+1 by decide,odds_first,show 1=0+1 by decide,odds_first] at ho
  change 0+T (T (T a))%2+T (T a)%2+T a%2+a%2=3 at ho
  change 16*T (T (T (T a)))=27*a+19 ∨
    16*T (T (T (T a)))=27*a+23 ∨ 16*T (T (T (T a)))=27*a+29
  unfold T at ho ⊢
  split_ifs at ho ⊢ <;> omega

theorem ring_pulse_of (Arg0 : type_of% @ring_distance) {x a b p q : ℕ} (ha : RingDoor x a) (hb : RingDoor x b)
    (hw : ∀ i<p, F i a%2=1 → 196608≤F i a)
    (hf : F p a=b) (ho : odds p a=q) (hq : 0<q) (hq' : q≤9)
    (ht : ∀ k, p=k+7 → ∃ u, F k a=256*u+187 ∧ b=162*u+119) :
    RingFive a b ∨ RingSeven a b := by
  have h₀ : a%2=1 := by obtain ⟨v,hv⟩ := ha.base;omega
  rcases Arg0 ha hb hw hf ho hq hq' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨u,hu,hv⟩ := ht 1 rfl
    refine Or.inl ⟨hf,ho,?_⟩
    change T a=_ at hu
    unfold T at hu
    split at hu <;> omega
  obtain ⟨u,hu,hv⟩ := ht 4 rfl
  have h₇ : odds 7 (256*u+187)=4 := by
    rw [show 256*u+187=187+2^7*(2*u) by omega,(Coverage.shift _ _ _).2.1]
    decide
  have h₄ : odds 4 a=3 := by
    rw [show 11=4+7 by decide,odds_add,hu,h₇] at ho
    omega
  refine Or.inr ⟨hf,ho,?_⟩
  rcases ring_four_line h₀ h₄ with he|he|he
  · exact ⟨0,by change 2048*b=2187*a+2899;linarith only [he,hu,hv]⟩
  · exact ⟨1,by change 2048*b=2187*a+3223;linarith only [he,hu,hv]⟩
  exact ⟨2,by change 2048*b=2187*a+3709;linarith only [he,hu,hv]⟩

theorem ring_pulse {x a b p q : ℕ} (ha : RingDoor x a) (hb : RingDoor x b)
    (hw : ∀ i<p, F i a%2=1 → 196608≤F i a)
    (hf : F p a=b) (ho : odds p a=q) (hq : 0<q) (hq' : q≤9)
    (ht : ∀ k, p=k+7 → ∃ u, F k a=256*u+187 ∧ b=162*u+119) :
    RingFive a b ∨ RingSeven a b :=
  ring_pulse_of ring_distance ha hb hw hf ho hq hq' ht

end
end Coverage.GcdAttack.Trio
