import Coverage.SevenFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem seven_back {x j n : ℕ} (hj : 0<j) (hn : 1≤n)
    (h : RollHit x (3^n*j-1)) :
    0<2^n*j-1 ∧ RollHit x (2^n*j-1) := by
  have ha : 2≤2^n*j := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0<2) hn) hj
  have he := (Guard.climb (show 2^n*j-1+1=2^n*j by omega)).1
  exact ⟨by omega,h.trans ⟨0,n,by change 3^n*j-1=_;omega⟩⟩

theorem seven_price_of (K : type_of% @seven_fork)
    {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    RollHit x (2^(q+1)*j-1) ∧ 2^q*(3*m+1)+1≤9^D*u ∧ q<D := by
  have hp : 0<j := by have := h.odd;omega
  have hb := seven_back hp (by omega : 1≤q+1) (K b h).2
  have ha := b.floor hb.1 hb.2
  have ht : 2^q*(3*m+1)+1≤9^D*u := by
    rw [h.land]
    have he : 2*4^q*j=2^q*(2^(q+1)*j) := by
      rw [show (4:ℕ)^q=2^q*2^q by rw [←mul_pow,show (2:ℕ)*2=4 by decide],pow_succ]
      ring
    rw [he]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  refine ⟨hb.2,ht,?_⟩
  by_contra! hd
  have hj : 9^D*u≤2^q*(m+1) := by
    rw [h.rise,←mul_assoc]
    apply Nat.mul_le_mul_right
    exact (Nat.pow_le_pow_left (by decide : 9≤2*8) D).trans
      (by rw [mul_pow];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))
  have := Nat.mul_le_mul_left (2^q) (show m+1≤3*m+1 by omega)
  omega

theorem seven_price {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    RollHit x (2^(q+1)*j-1) ∧ 2^q*(3*m+1)+1≤9^D*u ∧ q<D :=
  seven_price_of seven_fork b h

end
end Coverage.Direct
