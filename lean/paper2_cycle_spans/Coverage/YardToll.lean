import Coverage.YardShort
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem yard_toll_of (S : type_of% @yard_short) (P : type_of% @yard_price) (O : type_of% @yard_offset)
    {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j) :
    (3^(q+1)*j%4=1 → 2^(q+1)*(x+1)+1≤9^D*u) ∧
    4096*(x+1)+1≤9^D*u := by
  obtain ⟨hl,_,_,_,_,_,_,_,_,h₁,_⟩ := S b h
  have hp (ho : 3^(q+1)*j%4=1) : 2^(q+1)*(x+1)+1≤9^D*u := by
    have hu : 0<j := by have := h.odd;omega
    obtain ⟨ha,hb⟩ := seven_back hu (by omega : 1≤q) ((O b h).1 ho)
    have hh := b.floor ha hb
    have he : 2*4^q*j=2^(q+1)*(2^q*j) := by
      rw [show (4:ℕ)^q=2^q*2^q by rw [←mul_pow,show (2:ℕ)*2=4 by decide],pow_succ]
      ring
    rw [h.land,he]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  refine ⟨hp,?_⟩
  by_cases hq : q=11
  · have := hp (h₁ hq)
    subst q;exact this
  have he : 4096≤2^q := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 12≤q)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _).trans (P b h).2.1

theorem yard_toll {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j) :
    (3^(q+1)*j%4=1 → 2^(q+1)*(x+1)+1≤9^D*u) ∧
    4096*(x+1)+1≤9^D*u :=
  yard_toll_of yard_short yard_price yard_offset b h

end
end Coverage.Direct
