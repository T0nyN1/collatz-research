import Coverage.GateLift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem gate_arms_of (D : type_of% @neg_five_run)
    {x z m u v : ℕ} (hx : 3*z<8*x+25) (h : z+5=8^(m+1)*u)
    (hv : 9^m*u=8*v+5) (hu : 5≤u) :
    let d := 8^m*u
    let a := 3*d-5
    let b := 2^(2*m+1)*u-1
    0<b ∧ b≤a ∧ a<x ∧ F (3*m+3) a=9*v+5-1 ∧ F (2*m+4) b=3*(9*v+5)+2 := by
  intro d a b
  have hd : 5≤d := hu.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<8^m))
  have hz : z+5=8*d := by rw [h,pow_succ',mul_assoc]
  have ha : a+5 = 8^m*(3*u) := by
    rw [show 8^m*(3*u)=3*d by unfold d;ring]
    unfold a;omega
  have hl : u≤2^(2*m)*u := Nat.le_mul_of_pos_left _ (by positivity)
  have hk : 2^(2*m)*u≤d := by
    rw [pow_mul, show (2:ℕ)^2=4 by decide]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 4≤8) _)
  have hb : b+1=2^(2*m+1)*u := by unfold b;rw [pow_succ',mul_assoc];omega
  have hm : b+1=2*(2^(2*m)*u) := by rw [hb,pow_succ',mul_assoc]
  refine ⟨by omega,by unfold a;omega,by unfold a;omega,?_,?_⟩
  · have ht := D ha
    rw [show 9^m*(3*u)=3*(9^m*u) by ring,hv] at ht
    rw [addF (3*m) 3]
    generalize F (3*m) a=y at ht ⊢
    change T (T (T y))=9*v+5-1
    unfold T;split_ifs <;> omega
  have ht := (Guard.climb hb).1
  rw [pow_succ',mul_assoc,pow_mul,show (3:ℕ)^2=9 by decide,hv] at ht
  rw [show 2*m+4=2*m+1+3 by omega,addF]
  generalize F (2*m+1) b=y at ht ⊢
  change T (T (T y))=3*(9*v+5)+2
  unfold T;split_ifs <;> omega

theorem gate_arms {x z m u v : ℕ} (hx : 3*z<8*x+25) (h : z+5=8^(m+1)*u)
    (hv : 9^m*u=8*v+5) (hu : 5≤u) :
    let d := 8^m*u
    let a := 3*d-5
    let b := 2^(2*m+1)*u-1
    0<b ∧ b≤a ∧ a<x ∧ F (3*m+3) a=9*v+5-1 ∧ F (2*m+4) b=3*(9*v+5)+2 :=
  gate_arms_of neg_five_run hx h hv hu
end
end Coverage.Direct
