import Coverage.PivotFactor
import Coverage.FlankBack
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem pivot_price_of (A : type_of% @pivot_factor) (S : type_of% @pivot_shift) (B : type_of% @flank_back) (T₁ : type_of% @border_twelve)
    {x v g L : ℕ} (p : Meter x v g L) {q u w d l : ℕ}
    (hq : 3≤q) (he : 2*(4^q*u+1)=3*d+1) (hw : 3^q*u+1=2*w+1)
    (h : Flank x (9*w+2) (3*w+2) l) : L≤10+l ∧ (3<q → L<10+l) := by
  obtain ⟨k,rfl,ha⟩ := A hq he hw
  obtain ⟨hu,hv⟩ := S k
  have ht : Flank x (1024*k+7+1) (1024*k+7) (10+l) := Or.symm (B h hu hv)
  obtain ⟨hl,_,hs⟩ := T₁ p (a:=1024*k+7) (by omega) (by omega) ht
  exact ⟨hl,by omega⟩

theorem pivot_price {x v g L : ℕ} (p : Meter x v g L) {q u w d l : ℕ}
    (hq : 3≤q) (he : 2*(4^q*u+1)=3*d+1) (hw : 3^q*u+1=2*w+1)
    (h : Flank x (9*w+2) (3*w+2) l) : L≤10+l ∧ (3<q → L<10+l) :=
  pivot_price_of pivot_factor pivot_shift flank_back border_twelve p hq he hw h

end
end Coverage.Direct
