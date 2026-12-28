import Coverage.ElevenLine
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

theorem eleven_path_cases :
    ∀ (k : Fin 12) (u : Fin 28), 0<k.val →
      8*3^k.val<9*2^u.val → 8*100^k.val*2^u.val<9*303^k.val →
      (k.val=5 ∧ u.val=8) ∨ (k.val=7 ∧ u.val=11) ∨ (k.val=10 ∧ u.val=16) := by decide

theorem eleven_distance {x a b p q : ℕ} (ha : RingDoor x a) (hb : RingDoor x b)
    (hw : ∀ i<p, F i a%2=1 → 196608≤F i a)
    (hf : F p a=b) (ho : odds p a=q) (hq : 0<q) (hq' : q≤11) :
    (q=5 ∧ p=8) ∨ (q=7 ∧ p=11) ∨ (q=10 ∧ p=16) := by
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
  exact eleven_path_cases ⟨q,by omega⟩ ⟨p,hp⟩ hq h₃ h₄


structure ElevenTen (u v : ℕ) : Prop where
  hit : F 16 u=v
  weight : odds 16 u=10
  line : ∃ i : Fin 20, 65536*v=59049*u+elevenTen i.val

def ElevenEdge (a b : ℕ) := RingSeven a b ∨ RingFive a b ∨ ElevenTen a b

theorem eleven_next_of (N : type_of% @ring_short_neighbors) (C : type_of% @ring_short_corridor)
    (B : type_of% @lift_cheap) (D : type_of% @eleven_line)
    {x z i j M : ℕ} (hx : 196608≤x) (hz : 0<z)
    (H : Segment x M (arcOdd z) (arcLen z)) (no : ¬LiftVisit x M (arcOdd z)) (htop : j+4≤M)
    (hi : arcLen z (i+3)=3) (hj : arcLen z (j+3)=3) (hl : i<j) (hu : j ≤ i+11)
    (hn : ∀ k, i < k → k < j → arcLen z (k+3)≠3) :
    ElevenEdge (arcOdd z (i+4)) (arcOdd z (j+4)) := by
  by_cases h : j ≤ i+9
  · rcases N hx hz H no htop hi hj hl h with h|h
    · exact .inr (.inl h)
    exact .inl h
  obtain ⟨hb,ht,u,hw,hv⟩ := C hz H no j htop hj
  have ha := (C hz H no i (by omega) hi).1
  have hm := (arc_mono hz).monotone (show i+4≤j+4 by omega)
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hm
  have hf : F p (arcOdd z (i+4))=arcOdd z (j+4) := by unfold arcOdd;rw [hp,addF]
  have ho : odds p (arcOdd z (i+4))=j-i := by
    have hq := (arc_time hz (j+4)).1
    rw [hp,odds_add,(arc_time hz _).1] at hq
    unfold arcOdd
    omega
  have hh : ∀ t<p, F t (arcOdd z (i+4))%2=1 → 196608≤F t (arcOdd z (i+4)) := by
    intro t ht' hh
    have := arc_before (x:=arcOdd z (i+4)) ht'.le
    exact hx.trans (ring_band_floor hz H (i+4) t (by omega) hh)
  have hd := eleven_distance ha hb hh hf ho (by omega) (by omega)
  have hp' : p=16 := by omega
  have hij : i+4+6=j := by omega
  subst p
  refine .inr (.inr ⟨hf,by omega,?_⟩)
  let y := fun k => arcOdd z (i+4+k)
  let s := fun k => arcLen z (i+4+k)
  have hb' (k) (hk : k<6) : 1≤s k ∧ s k≤2 ∧ 2^(s k)*y (k+1)=3*y k+1 := by
    have hh' := hn (i+1+k) (by omega) (by omega)
    rw [show i+1+k+3=i+4+k by omega] at hh'
    have hd' := (B H no).cap (i+4+k) (by omega)
    obtain ⟨hl',hu'⟩ := H.step (i+4+k) (by omega)
    exact ⟨hl',by unfold s;omega,by unfold s y;rw [←add_assoc];exact hu'⟩
  have hs (k : ℕ) : arcTick z (i+4+(k+1))=arcTick z (i+4+k)+s k := by
    rw [←add_assoc]; exact ring_tick_step hz _
  have ht' : s 0+s 1+s 2+s 3+s 4+s 5=9 := by
    have h₀ : arcTick z j=arcTick z (i+4)+9 := by omega
    rw [←hij,hs 5,hs 4,hs 3,hs 2,hs 1,hs 0,Nat.add_zero] at h₀
    omega
  exact D hb' ht' (by unfold y; rw [hij,hw,hv];omega)

theorem eleven_next {x z i j M : ℕ} (hx : 196608≤x) (hz : 0<z)
    (H : Segment x M (arcOdd z) (arcLen z)) (no : ¬LiftVisit x M (arcOdd z)) (htop : j+4≤M)
    (hi : arcLen z (i+3)=3) (hj : arcLen z (j+3)=3) (hl : i<j) (hu : j ≤ i+11)
    (hn : ∀ k, i < k → k < j → arcLen z (k+3)≠3) :
    ElevenEdge (arcOdd z (i+4)) (arcOdd z (j+4)) :=
  eleven_next_of ring_short_neighbors ring_short_corridor lift_cheap eleven_line hx hz H no
    htop hi hj hl hu hn

end
end Coverage.Direct
