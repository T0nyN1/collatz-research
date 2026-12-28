import Coverage.TrioRollFloor
import Coverage.IntoDouble

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem roll_odd_one (u : ℕ) :
    F 2 (9*(4*u+1)+2)=9*(9*u+2)+8 ∧ F 3 (2*(4*u+1)-1)=9*u+2 := by
  change T (T (9*(4*u+1)+2))=9*(9*u+2)+8 ∧ T (T (T (2*(4*u+1)-1)))=9*u+2
  constructor <;> unfold T <;> split_ifs <;> omega

theorem roll_odd_three (u : ℕ) :
    F 3 (9*(4*u+3)+2)=9*F 2 (2*u+1)+2 ∧ F 3 (2*(4*u+3)-1)=F 1 (2*u+1) := by
  change T (T (T (9*(4*u+3)+2)))=9*T (T (2*u+1))+2 ∧
    T (T (T (2*(4*u+3)-1)))=T (2*u+1)
  have he : T (T (9*(4*u+3)+2))=9*T (2*u+1)+4 := by
    unfold T
    split_ifs <;> omega
  have hf (z : ℕ) : T (9*z+4)=9*T z+2 := by
    unfold T
    split_ifs <;> omega
  constructor
  · rw [he,hf]
  unfold T
  split_ifs <;> omega

theorem RollBase.three_of (Arg0 : type_of% @roll_odd_three) {x m : ℕ} (h : RollBase x m) (hx : LeastBad x) (hc : m%4=3) :
    m%8=7 ∧ 3*m<x ∧ 6*m+1<2*x ∧
      ∃ v, 8*v=9*m+1 ∧ m<v ∧ F 3 (9*m+2)=9*v+2 := by
  obtain ⟨hm,_,hl,_,_,hh⟩ := h.range hx
  have hg : 3*m<x := by
    by_contra! he
    have ht : F 2 x=(3*x+1)/4 := by
      change T (T x)=(3*x+1)/4
      unfold T
      split_ifs <;> omega
    have hb : Bad ((3*x+1)/4) := by rw [←ht];exact hx.1.along _
    have := hx.2 _ hb
    omega
  let u := m/4
  have hu : m=4*u+3 := by unfold u;omega
  have hf : F 3 (9*m+2)=9*F 2 (2*u+1)+2 := by rw [hu];exact (Arg0 u).1
  have hw := h.least (F 2 (2*u+1)) (h.hit.trans ⟨3,0,hf⟩)
  have hk : m%8=7 ∧ 8*F 2 (2*u+1)=9*m+1 := by
    change m%8=7 ∧ 8*T (T (2*u+1))=9*m+1
    change m≤T (T (2*u+1)) at hw
    unfold T at hw ⊢
    split_ifs at hw ⊢ <;> omega
  exact ⟨hk.1,hg,by omega,_,hk.2,by omega,hf⟩

theorem RollBase.three {x m : ℕ} (h : RollBase x m) (hx : LeastBad x) (hc : m%4=3) :
    m%8=7 ∧ 3*m<x ∧ 6*m+1<2*x ∧
      ∃ v, 8*v=9*m+1 ∧ m<v ∧ F 3 (9*m+2)=9*v+2 :=
  RollBase.three_of roll_odd_three h hx hc


/-- The new low value can be connected to a strictly smaller H parameter. -/
theorem roll_low_descent_of (Arg0 : type_of% @roll_seed) (Arg1 : type_of% @roll_odd_one) (Arg2 : type_of% @roll_odd_three) {v : ℕ} (ho : v%2=1) :
    ∃ b, b<v ∧ RollHit (2*v-1) (9*b+2) := by
  by_cases hc : v%4=1
  · let u := v/4
    have he : v=4*u+1 := by unfold u;omega
    refine ⟨u,by omega,3,0,?_⟩
    rw [he]
    exact (Arg1 u).2
  let u := v/4
  have he : v=4*u+3 := by unfold u;omega
  obtain ⟨b,hb,hh⟩ := Arg0 (show 0<2*u+1 by omega)
  have h₁ : RollHit (2*v-1) (2*u+1) := by
    rw [he]
    exact ⟨3,1,(Arg2 u).2⟩
  exact ⟨b,by omega,h₁.trans hh⟩

theorem roll_low_descent {v : ℕ} (ho : v%2=1) :
    ∃ b, b<v ∧ RollHit (2*v-1) (9*b+2) :=
  roll_low_descent_of roll_seed roll_odd_one roll_odd_three ho

theorem roll_price_three_of (Arg0 : type_of% @roll_odd_three) {v k b : ℕ} (hc : v%4=3) (he : v+1=2*(3^k*b)) :
    ∃ a, 0<a ∧ a+1=2^k*b ∧ 2*a<v ∧
      F 3 (9*v+2)=9*F (k+2) a+2 ∧ F 3 (2*v-1)=F (k+1) a := by
  have hb : 0<b := by
    by_contra! hh
    rw [show b=0 by omega,mul_zero] at he
    omega
  have hp : 1<2^k*b := by
    cases k with
    | zero => simp only [pow_zero,one_mul] at he ⊢;omega
    | succ k =>
      rw [pow_succ',mul_assoc]
      have hq : 0<2^k*b := by positivity
      omega
  let a := 2^k*b-1
  have ha : a+1=2^k*b := by unfold a;omega
  have hh := (Guard.climb ha).1
  have hl := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by decide : 2≤3) k)
  let u := v/4
  have hv : v=4*u+3 := by unfold u;omega
  have hf : F k a=2*u+1 := by omega
  refine ⟨a,by omega,ha,by omega,?_⟩
  rw [addF k 2,addF k 1,hf,hv]
  exact Arg0 u

theorem roll_price_three {v k b : ℕ} (hc : v%4=3) (he : v+1=2*(3^k*b)) :
    ∃ a, 0<a ∧ a+1=2^k*b ∧ 2*a<v ∧
      F 3 (9*v+2)=9*F (k+2) a+2 ∧ F 3 (2*v-1)=F (k+1) a :=
  roll_price_three_of roll_odd_three hc he

end
end Coverage.GcdAttack.Trio

