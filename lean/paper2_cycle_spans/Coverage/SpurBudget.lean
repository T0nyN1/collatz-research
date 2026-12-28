import Coverage.SpurSource
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


structure SpurFunds (x w : ℕ) : Prop where
  pos : 81≤w
  one : SpurAt x (w-5)
  two : SpurAt x (2*w-5)
  six : SpurAt x (6*w-5)
  third : SpurAt x (w/3-5)
  small : SpurAt x (3*w-1)
  big : SpurAt x (27*w-1)

theorem spur_budget_of (N : type_of% @neg_five_run)
    {x z m u : ℕ} (hx : 3*z<4*x+5)
    (h : z+5=8^(m+3)*u) (hu : 0<u) :
    ∃ w, w=9^(m+2)*u ∧ F (3*(m+3)) z=9*w-5 ∧ SpurFunds x w := by
  let w := 9^(m+2)*u
  let d := 8^(m+2)*u
  have hz : z+5=8*d := by rw [h,pow_succ',mul_assoc]
  have hw : 81≤w := by
    unfold w;rw [pow_add,mul_right_comm]
    have : 0<9^m*u := by positivity
    omega
  have hd : 64≤d := by
    unfold d;rw [pow_add,mul_right_comm]
    have : 0<8^m*u := by positivity
    omega
  have hp : F (3*(m+3)) z+5=9*w := by rw [N h,pow_succ',mul_assoc]
  have low (j : ℕ) (hj : 0<j) (hl : j≤6) : SpurAt x (j*w-5) := by
    have h₁ := Nat.mul_le_mul_right d hj
    have h₂ := Nat.mul_le_mul_right d hl
    refine ⟨j*d-5,by omega,by omega,3*(m+2),?_⟩
    have ht : j*d-5+5=8^(m+2)*(j*u) := by 
      rw [mul_left_comm (8^(m+2))]
      exact Nat.sub_add_cancel (show 5≤j*d by omega)
    have := N ht
    rw [mul_left_comm (9^(m+2))] at this
    unfold w;omega
  have third : SpurAt x (w/3-5) := by
    let a := 8^(m+1)*u
    have ha : 8≤a := by
      unfold a;rw [pow_succ',mul_assoc]
      have : 0<8^m*u := by positivity
      omega
    have he : d=8*a := by unfold d a;rw [pow_succ',mul_assoc]
    have hf : w=3*(9^(m+1)*(3*u)) := by unfold w;rw [pow_succ'];ring
    refine ⟨3*a-5,by omega,by omega,3*(m+1),?_⟩
    have ht : 3*a-5+5=8^(m+1)*(3*u) := by rw [mul_left_comm (8^(m+1))];omega
    have := N ht
    omega
  have upper : 4*(2^(2*(m+2))*u)≤d := by
    rw [pow_mul,show (2:ℕ)^2=4 by decide,pow_add]
    unfold d
    rw [pow_add]
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 4≤8) m)
    rw [mul_right_comm _ (4^2),mul_right_comm _ (8^2)]
    omega
  have climb (j : ℕ) (hj : j≤3) : SpurAt x (3^j*w-1) := by
    let a := 2^(2*(m+2)+j)*u
    have ha : a=2^j*(2^(2*(m+2))*u) := by unfold a;rw [pow_add];ring
    have ht := Nat.mul_le_mul_right (2^(2*(m+2))*u)
      (Nat.pow_le_pow_right (by decide : 0<2) hj)
    have hlo : 2≤a := by
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤2*(m+2)+j by omega)
      have := Nat.mul_le_mul this hu
      unfold a;omega
    refine ⟨a-1,by omega,by omega,2*(m+2)+j,?_⟩
    have hm := (Guard.climb (show a-1+1=2^(2*(m+2)+j)*u by unfold a at *;omega)).1
    rw [pow_add,pow_mul,show (3:ℕ)^2=9 by decide,mul_right_comm] at hm
    unfold w
    rw [mul_comm (3^j)]
    omega
  refine ⟨w,rfl,by omega,hw,?_,?_,?_,third,?_,?_⟩
  · simpa only [one_mul] using low 1 (by decide) (by decide)
  · exact low 2 (by decide) (by decide)
  · exact low 6 (by decide) (by decide)
  · exact climb 1 (by decide)
  exact climb 3 (by decide)

theorem spur_budget {x z m u : ℕ} (hx : 3*z<4*x+5)
    (h : z+5=8^(m+3)*u) (hu : 0<u) :
    ∃ w, w=9^(m+2)*u ∧ F (3*(m+3)) z=9*w-5 ∧ SpurFunds x w :=
  spur_budget_of neg_five_run hx h hu

end
end Coverage.Direct
