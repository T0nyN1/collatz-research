import Coverage.SevenShort
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

set_option maxHeartbeats 600000 in
theorem seven_toll_of (S : type_of% @seven_short) (P : type_of% @seven_price) (O : type_of% @seven_offset)
    {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    8192*(3*m+1)+1≤9^D*u := by
  obtain ⟨hb,hp,_⟩ := P b h
  by_cases hq : 13≤q
  · have hi : 8192≤2^q := Nat.pow_le_pow_right (by decide : 0<2) hq
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _).trans hp
  obtain ⟨hl,_,_,_,_,_,_,_,_,h₁,_⟩ := S b h
  have hu : 0<j := by have := h.odd;omega
  have hd := h.land
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h.steps
  rw [pow_add 9,mul_assoc] at hd
  rw [pow_add 9,mul_assoc]
  rcases show q=11 ∨ q=12 by omega with rfl|rfl
  · have hi := (seven_back hu (by decide : 1≤11) ((O b h).1 (h₁ rfl))).2
    have hmod : 2^11*j-1+6*(3*(9^d*u))=1+6*(2796544*j) := by clear * - hd hu;omega
    have he := congrArg (· % 6) hmod
    simp only [Nat.add_mul_mod_self_left] at he
    have hl := b.unit_floor hi he
    clear * - hd hl
    omega
  · have hmod : 2^(12+1)*j-1+6*(3*(9^d*u))=1+6*(11186176*j) := by clear * - hd hu;omega
    have he := congrArg (· % 6) hmod
    simp only [Nat.add_mul_mod_self_left] at he
    have hl := b.unit_floor hb he
    clear * - hd hl
    omega

theorem seven_toll {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    8192*(3*m+1)+1≤9^D*u :=
  seven_toll_of seven_short seven_price seven_offset b h

end
end Coverage.Direct
