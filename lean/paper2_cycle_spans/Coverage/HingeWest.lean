import Coverage.HingeBranch
import Coverage.HingeMove
import Coverage.HingeSplit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio
set_option maxRecDepth 4096

theorem hinge_west_of (M : type_of% @hinge_move) (S : type_of% @hinge_branch) (G : type_of% @hinge_gate) (R : type_of% @border_rebase)
    {x v g L : ℕ} (p : Meter x v g L) :
    Wing x L 2 395 1152 := by
  refine M (i:=6) (y:=40499) (u:=118098) (z:=13502) (v:=39366) ?_ ?_ ?_ ?_
  · decide
  · decide
  · decide
  obtain ⟨a,b⟩ := S p
  intro n
  have h := G (x:=x) (L:=L) (c:=14) (z:=13502+39366*n)
    (show 9≤13499+39366*n by omega)
  rw [show 40499+118098*n=3*(13499+39366*n)+2 by omega]
  apply h
  · intro t ht
    have hu : Flank x (13502+39366*n) (13499+39366*n) t := Or.symm ht
    have he : F 1 (13499+39366*n)=F 1 (40498+118098*n) ∧ 2<F 1 (13499+39366*n) := by
      change T _=T _ ∧ 2<T _
      unfold T;split_ifs <;> omega
    exact b n (Or.symm (R hu he.1 he.2))
  rw [show 9*(13499+39366*n)+8=121499+354294*n by omega]
  exact a n

theorem hinge_west {x v g L : ℕ} (p : Meter x v g L) :
    Wing x L 2 395 1152 :=
  hinge_west_of hinge_move hinge_branch hinge_gate border_rebase p

end
end Coverage.Direct
