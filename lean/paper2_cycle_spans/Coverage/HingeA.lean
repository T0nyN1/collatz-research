import Coverage.HingeMirror
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem hinge_a_of (U : type_of% @hinge_back) (T₀ : type_of% @border_twelve)
    {x v g L : ℕ} (p : Meter x v g L) {j a b y u z w c : ℕ}
    (A : HitLine j (a+1) b y u) (B : HitLine j a b z w)
    (hk : j≤c ∧ 0<a ∧ (a+1)%3≠0 ∧ b%3=0) : Band x L c y u z w := by
  apply U (p:=0) A B hk.1
  intro n t h
  rw [show a+1+b*n=a+b*n+1 by omega] at h
  have ht : (a+1+b*n)%3≠0 := by
    rw [Nat.add_mod,Nat.mul_mod,hk.2.2.2]
    omega
  exact (T₀ p (a:=a+b*n) (by omega) (by omega) h).1

theorem hinge_a {x v g L : ℕ} (p : Meter x v g L) {j a b y u z w c : ℕ}
    (A : HitLine j (a+1) b y u) (B : HitLine j a b z w)
    (hk : j≤c ∧ 0<a ∧ (a+1)%3≠0 ∧ b%3=0) : Band x L c y u z w :=
  hinge_a_of hinge_back border_twelve p A B hk

end
end Coverage.Direct
