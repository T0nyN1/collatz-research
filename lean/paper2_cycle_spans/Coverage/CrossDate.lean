import Coverage.CrossRemove
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def CrossCap (x p q : ℕ) : Prop :=
  ∀ i j, crossH x p q i ≤ crossH x p q j+2*p

theorem cross_reduce {x p q i j : ℕ} (hq : 0<q)
    (h : crossH x p q i=crossH x p q j) :
    i ≡ j [MOD q/(q.gcd p)] := by
  let g := q.gcd p
  have hg : 0<g := Nat.gcd_pos_of_pos_left p hq
  have hi : q*arcTick x i+p*j = q*arcTick x j+p*i := by
    unfold crossH at h
    exact_mod_cast (show (q:ℤ)*arcTick x i+(p:ℤ)*j=(q:ℤ)*arcTick x j+(p:ℤ)*i by omega)
  have hv : q/g*arcTick x i+p/g*j = q/g*arcTick x j+p/g*i := by
    apply Nat.mul_left_cancel hg
    rw [mul_add,mul_add,←mul_assoc,←mul_assoc g (p/g),←mul_assoc,←mul_assoc g (p/g),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left q p),Nat.mul_div_cancel' (Nat.gcd_dvd_right q p)]
    exact hi
  apply Nat.ModEq.cancel_left_of_coprime (Nat.coprime_div_gcd_div_gcd hg)
  unfold Nat.ModEq
  simpa only [Nat.mul_add_mod_self_left] using (congrArg (fun a => a%(q/g)) hv.symm)

theorem cross_date_of (V : type_of% @cross_span) (C : type_of% @arc_ticks)
    {x p q L A i : ℕ} (l : ArcLoop x p q) (ht : CrossCap x p q)
    (ha : q*A=p*L) (hs : CrossSwap x L A i) :
    (∀ j, crossH x p q j ≤ crossH x p q i) ∧ arcOdd x (i+L)=8*arcOdd x i+1 := by
  rcases V l ha hs with ⟨c,hc,hv,_⟩|⟨hv,_⟩
  · have h := (cross_three (C l) hc).1
    subst c
    exact ⟨fun j => (ht j _).trans hv.ge,hc.step⟩
  exact (hv.not_ge (ht i _)).elim

theorem cross_date {x p q L A i : ℕ} (l : ArcLoop x p q) (ht : CrossCap x p q)
    (ha : q*A=p*L) (hs : CrossSwap x L A i) :
    (∀ j, crossH x p q j ≤ crossH x p q i) ∧ arcOdd x (i+L)=8*arcOdd x i+1 :=
  cross_date_of cross_span arc_ticks l ht ha hs
end
end Coverage.Direct
