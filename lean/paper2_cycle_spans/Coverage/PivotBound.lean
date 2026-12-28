import Coverage.PivotPay
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem pivot_bound_of (A : type_of% @blaze_tail) (P : type_of% @pivot_pay)
    {x v g L : ℕ} (p : Meter x v g L) {a t d : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ q f w r, q≤2 ∧ f%2=1 ∧ 3*d=4^(q+1)*f+1 ∧ w=3^q*f ∧
      w%2=1 ∧ FirstEven w r ∧ F r w%4=0 ∧ 1≤r ∧ r<261 ∧
      4+2*q≤t ∧ Flank x (9*w+2) (3*w+2) (t-(4+2*q)) := by
  obtain ⟨q,u,w,r,he,hu,hw,ho,hr,hz,h₁,_,h₂,h₃⟩ := A p hb hd h ht
  have hq : q≤2 := by
    by_contra! hi
    have := (P p hb hd he h hw ho hi).1
    omega
  have hm : 2∣u := ((by decide : Nat.Coprime 2 3).pow_right q).dvd_of_dvd_mul_left
    (by omega)
  obtain ⟨f,hf⟩ := hm
  have hl : 1≤r := by
    by_contra! hk
    have he' := hr.1
    rw [show r=0 by omega] at he'
    change w%2=0 at he'
    omega
  rw [hf,mul_left_comm (4^q)] at he
  rw [hf,mul_left_comm (3^q)] at hw
  exact ⟨q,f,w,r,hq,by omega,by rw [pow_succ',mul_assoc];omega,by omega,ho,hr,hz,hl,h₁,h₂,h₃⟩

theorem pivot_bound {x v g L : ℕ} (p : Meter x v g L) {a t d : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ q f w r, q≤2 ∧ f%2=1 ∧ 3*d=4^(q+1)*f+1 ∧ w=3^q*f ∧
      w%2=1 ∧ FirstEven w r ∧ F r w%4=0 ∧ 1≤r ∧ r<261 ∧
      4+2*q≤t ∧ Flank x (9*w+2) (3*w+2) (t-(4+2*q)) :=
  pivot_bound_of blaze_tail pivot_pay p hb hd h ht

end
end Coverage.Direct
