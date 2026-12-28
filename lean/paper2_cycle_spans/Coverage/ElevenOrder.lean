import Coverage.ElevenGroup
import Coverage.ElevenEncode
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

structure ElevenTrack (x K : ℕ) (y w : ℕ → ℕ) : Prop where
  size : 196608≤x
  head : ∀ i≤K, ElevenHead x (y i)
  move : ∀ i<K, ElevenMove (w i) (y i) (y (i+1))

structure ElevenSpacing (K : ℕ) (w : ℕ → ℕ) : Prop where
  bound : ∀ i<K, w i < 66
  double : ∀ i, i+1<K → 3≤w i → w (i+1)<3
  triple : ∀ i, i+2<K → 3≤w i → w (i+2)<3
  four : ∀ i, i+3<K → 3≤w i ∨ 3≤w (i+1) ∨ 3≤w (i+2) ∨ 3≤w (i+3)

theorem eleven_budget : ∀ i : Fin 66,
    (if i.val<3 then elevenC i.val≤1500000 else elevenC i.val≤700000000) := by decide +kernel

theorem eleven_short_line {i a b : ℕ} (h : ElevenMove i a b) (hi : i<3) :
    3^12*a≤2^19*b ∧ 2^19*b≤3^12*a+1500000 := by
  have hh := eleven_budget ⟨i,h.cap⟩
  have ht := h.line
  simp only [hi,ite_true,elevenP,elevenQ] at hh ht
  omega

theorem eleven_long_line {i a b : ℕ} (h : ElevenMove i a b) (hi : 3 ≤ i) :
    2^27*b≤3^17*a+700000000 := by
  have hh := eleven_budget ⟨i,h.cap⟩
  have ht := h.line
  simp only [hi.not_gt,ite_false,elevenP,elevenQ] at hh ht
  omega

theorem eleven_order {x K : ℕ} {y w : ℕ → ℕ} (H : ElevenTrack x K y w) :
    ElevenSpacing K w := by
  have hx := H.size
  have double (i : ℕ) (hi : i+1<K) (h : 3≤w i) : w (i+1)<3 := by
    by_contra! ht
    have h₀ := eleven_long_line (H.move i (by omega)) h
    have h₁ := eleven_long_line (H.move (i+1) hi) ht
    linarith only [hx,h₀,h₁,(H.head i (by omega)).cut,(H.head (i+2) hi).low]
  refine ⟨fun i hi => (H.move i hi).cap,double,?_,?_⟩
  · intro i hi h
    by_contra! ht
    have h₀ := eleven_long_line (H.move i (by omega)) h
    have h₁ := (eleven_short_line (H.move (i+1) (by omega)) (double i (by omega) h)).2
    have h₂ := eleven_long_line (H.move (i+2) hi) ht
    linarith only [hx,h₀,h₁,h₂,(H.head i (by omega)).cut,(H.head (i+3) hi).low]
  intro i hi
  by_contra! hg
  have h₀ := (eleven_short_line (H.move i (by omega)) hg.1).1
  have h₁ := (eleven_short_line (H.move (i+1) (by omega)) hg.2.1).1
  have h₂ := (eleven_short_line (H.move (i+2) (by omega)) hg.2.2.1).1
  have h₃ := (eleven_short_line (H.move (i+3) hi) hg.2.2.2).1
  linarith only [hx,h₀,h₁,h₂,h₃,(H.head i (by omega)).low,(H.head (i+4) hi).cut]

end
end Coverage.Direct
