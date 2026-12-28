import Coverage.PivotPrice
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem pivot_pay_of (E : type_of% @first_even) (B : type_of% @border_branch) (P : type_of% @pivot_price)
    {x v g L : ℕ} (p : Meter x v g L) {a t d q u w : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (he : 2*(4^q*u+1)=3*d+1)
    (h : Flank x (a+1) a t) (hw : 3^q*u+1=2*w+1) (ho : w%2=1)
    (hq : 3≤q) : L+2*q≤t+6 ∧ (3<q → L+2*q≤t+5) := by
  obtain ⟨r,hr⟩ := E w
  obtain ⟨ht,hk,_⟩ := B p hb hd he h hw ho hr
  obtain ⟨h₁,h₂⟩ := P p hq he hw hk
  omega

theorem pivot_pay {x v g L : ℕ} (p : Meter x v g L) {a t d q u w : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (he : 2*(4^q*u+1)=3*d+1)
    (h : Flank x (a+1) a t) (hw : 3^q*u+1=2*w+1) (ho : w%2=1)
    (hq : 3≤q) : L+2*q≤t+6 ∧ (3<q → L+2*q≤t+5) :=
  pivot_pay_of first_even border_branch pivot_price p hb hd he h hw ho hq

end
end Coverage.Direct
