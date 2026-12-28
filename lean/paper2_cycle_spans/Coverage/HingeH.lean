import Coverage.HingeMirror
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem hinge_h_of (U : type_of% @hinge_back)
    {x v g L : ℕ} (p : Meter x v g L) {j a b y u z w c : ℕ}
    (A : HitLine j (9*a+2) (9*b) y u) (B : HitLine j a b z w)
    (hk : j≤c) : Band x L c y u z w := by
  apply U (p:=0) A B (by omega)
  intro n t h
  rw [show 9*a+2+9*b*n=9*(a+b*n)+2 by ring] at h
  rcases h with ⟨h,e⟩|⟨h,e⟩
  · exact p.first (w:=a+b*n) (Or.inl ⟨h,rfl⟩) e
  exact p.first (w:=a+b*n) (Or.inr ⟨h,rfl⟩) e

theorem hinge_h {x v g L : ℕ} (p : Meter x v g L) {j a b y u z w c : ℕ}
    (A : HitLine j (9*a+2) (9*b) y u) (B : HitLine j a b z w)
    (hk : j≤c) : Band x L c y u z w :=
  hinge_h_of hinge_back p A B hk

end
end Coverage.Direct
