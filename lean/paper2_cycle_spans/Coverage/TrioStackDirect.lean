import Coverage.TrioStackGate
import Coverage.TrioRollThird

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem stack_direct_level_of (Arg0 : type_of% @roll_third_hit) {x k d w : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (hl : 2<w) :
    0<x/8 ∧ x/8<x ∧ F (k+3) x=9*w+2 ∧ 9*F k (x/8)+2=w := by
  obtain ⟨a,_,ha,ht⟩ := Arg0 hw
  rw [show a=x by omega] at ht
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hk
  have hd : 0<d := by
    by_contra! hh
    rw [show d=0 by omega,mul_zero] at hx
    omega
  have hz : x/8+1=2^q*d := by
    rw [hq,show 2+q+1=3+q by omega,pow_add,mul_assoc,show (2:ℕ)^3=8 by decide] at hx
    omega
  have hf := (Guard.climb hz).1
  rw [hq,pow_add,mul_assoc,show (3:ℕ)^2=9 by decide] at hw
  have hp : 0<x/8 := by
    cases q with
    | zero => simp only [pow_zero,one_mul] at hw hz;omega
    | succ q =>
      rw [pow_succ',mul_assoc] at hz
      have := show 0<2^q*d from by positivity
      omega
  refine ⟨hp,by omega,ht,?_⟩
  rw [hq,add_comm 2 q,addF q 2]
  change 9*T (T (F q (x/8)))+2=w
  unfold T
  split_ifs <;> omega

theorem stack_direct_level {x k d w : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (hl : 2<w) :
    0<x/8 ∧ x/8<x ∧ F (k+3) x=9*w+2 ∧ 9*F k (x/8)+2=w :=
  stack_direct_level_of roll_third_hit hk hx hw hl

theorem stack_direct_pair_of (Arg0 : type_of% @stack_direct_level) {x k d w n u : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (hl : 2<w) (he : w=2*4^(1+n)*u) :
    0<x/8 ∧ x/8<x ∧ F (k+2*n+6) x=3^(n+3)*u+1 ∧
      F (k+2*n+3) (x/8)=3^n*u+1 := by
  obtain ⟨ha,hb,ht,hv⟩ := Arg0 hk hx hw hl
  have hg : 4*(2*4^(1+n)*u)+1=9^1*(4*F k (x/8)+1) := by norm_num;omega
  refine ⟨ha,hb,?_,?_⟩
  · rw [show k+2*n+6=k+3+(2*(1+n)+1) by omega,addF (k+3),ht,he,stack_high,
      show 1+n+2=n+3 by omega]
  rw [show k+2*n+3=k+(2*(1+n)+1) by omega,addF k]
  exact stack_code_three.1.extend hg

theorem stack_direct_pair {x k d w n u : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (hl : 2<w) (he : w=2*4^(1+n)*u) :
    0<x/8 ∧ x/8<x ∧ F (k+2*n+6) x=3^(n+3)*u+1 ∧
      F (k+2*n+3) (x/8)=3^n*u+1 :=
  stack_direct_pair_of stack_direct_level hk hx hw hl he

theorem stack_direct_bare_of (Arg0 : type_of% @stack_direct_pair) {x k d w n u t : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (he : w=2*4^(n+2)*u) (hu : u%2=1)
    (hb : 3^n*u=128*t+79) :
    0<x/8 ∧ x/8<x ∧ F (k+2*n+15) x=81*t+50 ∧
      F (k+2*n+12) (x/8)=3*(81*t+50)+2 := by
  have hl : 2<w := by
    have hp : 0<u := by omega
    have hg : 0<4^n*u := by positivity
    rw [he,show n+2=2+n by omega,pow_add,mul_assoc,mul_assoc,show (4:ℕ)^2=16 by decide]
    omega
  have hc : w=2*4^(1+(n+1))*u := by rwa [show 1+(n+1)=n+2 by omega]
  obtain ⟨ha,hg,hy,hz⟩ := Arg0 hk hx hw hl hc
  refine ⟨ha,hg,?_,?_⟩
  · rw [show k+2*n+15=k+2*(n+1)+6+1+6 by omega,addF (k+2*(n+1)+6+1) 6,
      addF (k+2*(n+1)+6) 1,hy,stack_odd_tail hu (n+3),←addF,
      show 3^(n+3)*u=27*(128*t+79) by rw [add_comm n 3,pow_add,mul_assoc,hb];rfl]
    exact (stack_bare_trace t).1
  rw [show k+2*n+12=k+2*(n+1)+3+1+6 by omega,addF (k+2*(n+1)+3+1) 6,
    addF (k+2*(n+1)+3) 1,hz,stack_odd_tail hu n,←addF,hb]
  exact (stack_bare_trace t).2

theorem stack_direct_bare {x k d w n u t : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (he : w=2*4^(n+2)*u) (hu : u%2=1)
    (hb : 3^n*u=128*t+79) :
    0<x/8 ∧ x/8<x ∧ F (k+2*n+15) x=81*t+50 ∧
      F (k+2*n+12) (x/8)=3*(81*t+50)+2 :=
  stack_direct_bare_of stack_direct_pair hk hx hw he hu hb

theorem stack_direct_offset_of (Arg0 : type_of% @stack_direct_pair) {x k d w n u t : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (he : w=4^(n+2)*u) (hu : 0<u)
    (hb : 3^(n+1)*u=512*t+297) :
    0<x/8 ∧ x/8<x ∧ F (k+2*n+16) x=81*t+47 ∧
      F (k+2*n+13) (x/8)=3*(81*t+47)+2 := by
  have hl : 2<w := by
    have hg : 0<4^n*u := by positivity
    rw [he,show n+2=2+n by omega,pow_add,mul_assoc,show (4:ℕ)^2=16 by decide]
    omega
  have hc : w=2*4^(1+n)*(2*u) := by
    rw [he,show n+2=1+n+1 by omega,pow_succ']
    ring
  obtain ⟨ha,hg,hy,hz⟩ := Arg0 hk hx hw hl hc
  refine ⟨ha,hg,?_,?_⟩
  · rw [show k+2*n+16=k+2*n+6+1+9 by omega,addF (k+2*n+6+1) 9,
      addF (k+2*n+6) 1,hy,stack_even_tail,
      show 3^(n+3+1)*u=27*(512*t+297) by
        rw [show n+3+1=3+(n+1) by omega,pow_add 3 3,mul_assoc,hb];rfl]
    exact (stack_offset_trace t).1
  rw [show k+2*n+13=k+2*n+3+1+9 by omega,addF (k+2*n+3+1) 9,
    addF (k+2*n+3) 1,hz,stack_even_tail,hb]
  exact (stack_offset_trace t).2

theorem stack_direct_offset {x k d w n u t : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (he : w=4^(n+2)*u) (hu : 0<u)
    (hb : 3^(n+1)*u=512*t+297) :
    0<x/8 ∧ x/8<x ∧ F (k+2*n+16) x=81*t+47 ∧
      F (k+2*n+13) (x/8)=3*(81*t+47)+2 :=
  stack_direct_offset_of stack_direct_pair hk hx hw he hu hb

end
end Coverage.GcdAttack.Trio

