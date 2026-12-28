import Coverage.HingeMirror
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem hinge_z_of (U : type_of% @hinge_back) (M : type_of% @flank_odd) (N : type_of% @flank_loan)
    {x v g L : ℕ} (p : Meter x v g L) {j a b y u z w c : ℕ}
    (A : HitLine j (3*a-1) (3*b) y u) (B : HitLine j a b z w)
    (hk : j+1≤c ∧ a%3≠0 ∧ b%3=0) : Band x L c y u z w := by
  apply U (p:=1) A B hk.1
  intro n t h
  rw [show 3*a-1+3*b*n=3*(a+b*n)-1 by rw [mul_assoc,mul_add];omega] at h
  have ht : (a+b*n)%3≠0 := by
    rw [Nat.add_mod,Nat.mul_mod,hk.2.2]
    omega
  rcases show (a+b*n)%3=1 ∨ (a+b*n)%3=2 by omega with he|he
  · have := M p (Or.inr he) h
    omega
  have := (N p he h).1
  omega

theorem hinge_z {x v g L : ℕ} (p : Meter x v g L) {j a b y u z w c : ℕ}
    (A : HitLine j (3*a-1) (3*b) y u) (B : HitLine j a b z w)
    (hk : j+1≤c ∧ a%3≠0 ∧ b%3=0) : Band x L c y u z w :=
  hinge_z_of hinge_back flank_odd flank_loan p A B hk

end
end Coverage.Direct
