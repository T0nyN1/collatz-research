import Coverage.FlankFar
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_right_of (J : type_of% @RollHit.trans)
    {x v g L : ℕ} (p : Meter x v g L) {z t : ℕ}
    (hz : z%2=0) (hm : z%3=1) (h : Flank x (3*z-1) z t) : L≤t := by
  let w := z/3
  have hb : 3*z-1=9*w+2 := by unfold w;omega
  have he : F 1 z=F 1 w := by
    change T z=T w
    unfold w T
    split_ifs <;> omega
  rw [hb] at h
  rcases h with ⟨h,e⟩|⟨h,e⟩
  · cases t with
    | zero => change z=1 at e;omega
    | succ t =>
      rw [Nat.add_comm t,addF,he] at e
      rw [Nat.add_comm t]
      exact p.first (w:=w) (Or.inl ⟨h,rfl⟩) (by rw [addF];exact e)
  exact p.first (w:=w) (Or.inr ⟨J h ⟨1,1,he⟩,rfl⟩) e

theorem flank_right {x v g L : ℕ} (p : Meter x v g L) {z t : ℕ}
    (hz : z%2=0) (hm : z%3=1) (h : Flank x (3*z-1) z t) : L≤t :=
  flank_right_of RollHit.trans p hz hm h

end
end Coverage.Direct
