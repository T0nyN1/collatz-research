import Coverage.SevenPrice
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

structure SevenLine (r e a t v c l : ℕ) : Prop where
  size : e≤r
  pos : 0<a
  fee : a≤8^e
  ref : v<2*4^r
  align : 9^e*v=2*4^r*c+1
  base : 5≤a*v
  scale : a*(2*4^r)=2^t*l
  run : F t (a*v-5)+1=3^r*c
  rise : 3^odds t (a*v-5)*l=3^r*9^e

def SevenRow (r : ℕ) : Prop := ∃ e a t v c l, SevenLine r e a t v c l

theorem seven_base (Q : type_of% @alt_quad) (N : type_of% @neg_five_run) (S : type_of% @Coverage.shift)
    {m D u r k : ℕ} (hu : 0<u) (hm : m+1=8^D*u)
    (hl : 9^D*u=2*4^r*k+1) (hD : r<D) (L : SevenRow r) :
    SpurAt (3*m) (3^r*k-1) := by
  obtain ⟨e,a,t,v,c,l,L⟩ := L
  obtain ⟨j,hj⟩ : ∃ j,D=e+(j+1) := ⟨D-e-1,by have := L.size;omega⟩
  let w := 9^(j+1)*u
  let d := 8^(j+1)*u
  have hw : 9^e*w=2*4^r*k+1 := by unfold w;rw [←mul_assoc,←pow_add,←hj,hl]
  have hB : Nat.Coprime (2*4^r) (7*9^e) := by
    apply Nat.Coprime.mul_right
    · exact (by decide : Nat.Coprime 2 7).mul_left ((by decide : Nat.Coprime 4 7).pow_left _)
    exact Nat.Coprime.pow_right _ ((by decide : Nat.Coprime 2 9).mul_left
      ((by decide : Nat.Coprime 4 9).pow_left _))
  have h₁ : 7*9^e*w=2*4^r*(7*k)+7 := by rw [mul_assoc 7,hw];ring
  have h₂ : 7*9^e*v=2*4^r*(7*c)+7 := by rw [mul_assoc 7,L.align];ring
  obtain ⟨i,hw',hk'⟩ := Q (by positivity) hB L.ref h₁ h₂
  rw [mul_assoc 7] at hk'
  have hk : k=c+9^e*i := by omega
  have hd : 8≤d := by
    have := hu
    have hb : 0<8^j*u := by positivity
    unfold d;rw [pow_succ',mul_assoc];omega
  have hp := Nat.mul_le_mul L.pos hd
  have hf : a*d≤m+1 := by
    apply (Nat.mul_le_mul_right _ L.fee).trans
    unfold d;rw [←mul_assoc,←pow_add,←hj,←hm]
  have ha : a*d-5+5=8^(j+1)*(a*u) := by
    rw [mul_left_comm (8^(j+1))]
    exact Nat.sub_add_cancel (show 5≤a*d by omega)
  have he : F (3*(j+1)) (a*d-5)+5=a*w := by rw [N ha,mul_left_comm (9^(j+1))]
  have hr : F (3*(j+1)) (a*d-5)=a*v-5+2^t*(l*i) := by
    have := L.base
    rw [hw',mul_add a,←mul_assoc a (2*4^r) i,L.scale,mul_assoc] at he
    omega
  refine ⟨a*d-5,by omega,by omega,3*(j+1)+t,?_⟩
  have hs : F t (a*v-5+2^t*(l*i))=F t (a*v-5)+3^odds t (a*v-5)*(l*i) :=
    (S _ _ _).2.2
  rw [addF,hr,hs,←mul_assoc (3^odds t (a*v-5)),L.rise,hk,mul_add,mul_assoc]
  have := L.run
  omega

theorem seven_ladder_of (Q : type_of% @alt_quad) (N : type_of% @neg_five_run) (S : type_of% @Coverage.shift)
    {m D u q j : ℕ} (h : SevenData m D u q j) (hd : q<D) {r s : ℕ} (hr : q=r+s) (L : SevenRow r) :
    SpurAt (3*m) (3^(q+s)*j-1) := by
  subst q
  have hl := h.land
  rw [pow_add 4,←mul_assoc 2,mul_assoc (2*4^r)] at hl
  have he := seven_base Q N S h.pos h.rise hl (by omega) L
  have hj : 0<j := by have := h.odd;omega
  have hx : 0<3^r*(4^s*j) := by positivity
  have ha : 3^r*(4^s*j)-1+1=2^(2*s)*(3^r*j) := by
    rw [pow_mul,show (2:ℕ)^2=4 by decide,mul_left_comm (4^s)];omega
  have hf := (Guard.climb ha).1
  rw [show r+s+s=2*s+r by omega,pow_add,mul_assoc]
  have hh : 3^(2*s)*(3^r*j)-1=F (2*s) (3^r*(4^s*j)-1) := by omega
  rw [hh]
  exact he.run _

theorem seven_ladder {m D u q j : ℕ} (h : SevenData m D u q j) (hd : q<D) {r s : ℕ} (hr : q=r+s) (L : SevenRow r) :
    SpurAt (3*m) (3^(q+s)*j-1) :=
  seven_ladder_of alt_quad neg_five_run Coverage.shift h hd hr L

end
end Coverage.Direct
