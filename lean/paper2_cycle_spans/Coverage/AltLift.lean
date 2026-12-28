import Coverage.AltQuad
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

structure AltLine (m p e a t v c l : ℕ) : Prop where
  size : e≤m
  pos : 0<a
  fee : 4*a≤8^e
  ref : v<2*4^m
  align : 9^e*v=2*4^m*c+7
  base : 5≤a*v
  scale : a*(2*4^m)=2^t*l
  run : F t (a*v-5)+1=3^p*c
  rise : 3^odds t (a*v-5)*l=3^p*9^e

def AltWitness (m p : ℕ) : Prop := ∃ e a t v c l, AltLine m p e a t v c l

theorem alt_lift_of (Q : type_of% @alt_quad) (N : type_of% @neg_five_run) (S : type_of% @Coverage.shift)
    {x z M u m k : ℕ} (h : AltData x z M u m k) {p : ℕ}
    (hM : m<M) (L : AltWitness m p) : SpurAt x (3^p*k-1) := by
  obtain ⟨e,a,t,v,c,l,L⟩ := L
  obtain ⟨j,hj⟩ : ∃ j,M=e+(j+1) := ⟨M-e-1,by have := L.size;omega⟩
  let w := 9^(j+1)*u
  let d := 8^(j+1)*u
  have hw : 9^e*w=2*4^m*k+7 := by unfold w;rw [←mul_assoc,←pow_add,←hj,h.link]
  have hB : Nat.Coprime (2*4^m) (9^e) :=
    Nat.Coprime.pow_right _ ((by decide : Nat.Coprime 2 9).mul_left
      ((by decide : Nat.Coprime 4 9).pow_left _))
  obtain ⟨r,hw',hk⟩ := Q (by positivity) hB L.ref hw L.align
  have hd : 8≤d := by
    have := h.pos
    have hb : 0<8^j*u := by positivity
    unfold d;rw [pow_succ',mul_assoc];omega
  have hp := Nat.mul_le_mul L.pos hd
  have hf : 4*(a*d)≤4*x := by
    rw [←mul_assoc]
    apply (Nat.mul_le_mul_right _ L.fee).trans
    unfold d;rw [←mul_assoc,←pow_add,←hj];exact h.fee
  have ha : a*d-5+5=8^(j+1)*(a*u) := by
    rw [mul_left_comm (8^(j+1))]
    exact Nat.sub_add_cancel (show 5≤a*d by omega)
  have he : F (3*(j+1)) (a*d-5)+5=a*w := by rw [N ha,mul_left_comm (9^(j+1))]
  have hr : F (3*(j+1)) (a*d-5)=a*v-5+2^t*(l*r) := by
    have := L.base
    rw [hw',mul_add a,←mul_assoc a (2*4^m) r,L.scale,mul_assoc] at he
    omega
  refine ⟨a*d-5,by omega,by omega,3*(j+1)+t,?_⟩
  have hs : F t (a*v-5+2^t*(l*r))=F t (a*v-5)+3^odds t (a*v-5)*(l*r) :=
    (S _ _ _).2.2
  rw [addF,hr,hs,←mul_assoc (3^odds t (a*v-5)),L.rise,hk,mul_add,mul_assoc]
  have := L.run
  omega

theorem alt_lift {x z M u m k : ℕ} (h : AltData x z M u m k) {p : ℕ}
    (hM : m<M) (L : AltWitness m p) : SpurAt x (3^p*k-1) :=
  alt_lift_of alt_quad neg_five_run Coverage.shift h hM L

end
end Coverage.Direct
