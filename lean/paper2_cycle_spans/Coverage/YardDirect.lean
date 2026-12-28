import Coverage.YardBound
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def YardAllowed (x D u q j : ℕ) : Prop :=
  SevenShape q j ∧ 80≤D ∧ q<D ∧ 2^q*(x+1)+1≤9^D*u ∧
  (3^(q+1)*j%4=1 → 2^(q+1)*(x+1)+1≤9^D*u) ∧ 4096*(x+1)+1≤9^D*u

theorem yard_direct_of (P : type_of% @yard_price) (S : type_of% @yard_short) (T₁ : type_of% @yard_toll) (B : type_of% @yard_bound)
    {x m D u q j : ℕ} (hx : 3*m≤x) (h : SevenData m D u q j)
    (hc : ¬YardAllowed x D u q j) : AltVia x (9*m+2) := by
  by_contra he
  have b := yard_of_not hx he
  obtain ⟨_,hp,hq⟩ := P b h
  exact hc ⟨S b h,B b h,hq,hp,T₁ b h⟩

theorem yard_direct {x m D u q j : ℕ} (hx : 3*m≤x) (h : SevenData m D u q j)
    (hc : ¬YardAllowed x D u q j) : AltVia x (9*m+2) :=
  yard_direct_of yard_price yard_short yard_toll yard_bound hx h hc

end
end Coverage.Direct
