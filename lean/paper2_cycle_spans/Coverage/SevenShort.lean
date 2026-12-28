import Coverage.SevenRows
import Coverage.SevenPrune
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def SevenShape (q j : ℕ) : Prop :=
  11≤q ∧ q≠13 ∧ q≠14 ∧ q≠15 ∧ q≠27 ∧ q≠28 ∧ q≠29 ∧ q≠30 ∧ q≠34 ∧
  (q=11 → 3^(q+1)*j%4=1) ∧ (q=12 → 3^(q+1)*j%4=3)

theorem seven_short_of (R : type_of% @seven_rows) (P : type_of% @seven_prune)
    {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    SevenShape q j := by
  obtain ⟨hn,hr,hs⟩ := P b h
  have hu := h.parity (q+1)
  have ht (i : ℕ) (hi : SevenRow i) :
      q≠i+1 ∧ (q=i → 3^(q+1)*j%4=3) ∧ (q=i+2 → 3^(q+1)*j%4=1) := by
    refine ⟨fun he => hn (by rwa [he,Nat.add_sub_cancel]),?_,?_⟩
    · intro he
      by_contra! ho
      exact hr (by omega) (by rwa [he])
    · intro he
      by_contra! ho
      exact hs (by omega) (by rwa [he,Nat.add_sub_cancel])
  obtain ⟨r2,r3,r5,r6,r8,r9,r12,r14,r26,r27,r29,r33⟩ := R
  have f2 := ht _ r2
  have f3 := ht _ r3
  have f5 := ht _ r5
  have f6 := ht _ r6
  have f8 := ht _ r8
  have f9 := ht _ r9
  have f12 := ht _ r12
  have f14 := ht _ r14
  have f26 := ht _ r26
  have f27 := ht _ r27
  have f29 := ht _ r29
  have f33 := ht _ r33
  have conflict {i : ℕ} (h₁ : q=i → 3^(q+1)*j%4=1)
      (h₂ : q=i → 3^(q+1)*j%4=3) : q≠i := by
    intro hi; have := h₁ hi;have := h₂ hi;omega
  have e₅ : q≠5 := conflict f3.2.2 f5.2.1
  have e₈ : q≠8 := conflict f6.2.2 f8.2.1
  have e₁ : q≠14 := conflict f12.2.2 f14.2.1
  have e₂ : q≠29 := conflict f27.2.2 f29.2.1
  refine ⟨?_,f12.1,e₁,f14.1,f26.1,f27.1,e₂,f29.1,f33.1,f9.2.2,f12.2.1⟩
  have hl := h.size
  have e₃ := f2.1
  have e₄ := f3.1
  have e₆ := f5.1
  have e₇ := f6.1
  have e₉ := f8.1
  have e₀ := f9.1
  clear * - hl e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₀
  omega

theorem seven_short {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    SevenShape q j :=
  seven_short_of seven_rows seven_prune b h

end
end Coverage.Direct
