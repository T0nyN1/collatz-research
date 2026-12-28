import Coverage.HingeWalk
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem hinge_move_of (W : type_of% @hinge_walk) (M : type_of% @flank_move)
    {x L c a b d e y u z v i : ℕ}
    (A : HitLine i a b y u) (B : HitLine i d e z v) (hp : 2<y ∧ 2<z)
    (h : Band x L (c+i) y u z v) : Band x L c a b d e := by
  intro n t ht
  obtain ⟨k,l⟩ := M ht (W A n) (W B n) (by omega) (by omega)
  have := h n l
  omega

theorem hinge_move {x L c a b d e y u z v i : ℕ}
    (A : HitLine i a b y u) (B : HitLine i d e z v) (hp : 2<y ∧ 2<z)
    (h : Band x L (c+i) y u z v) : Band x L c a b d e :=
  hinge_move_of hinge_walk flank_move A B hp h

end
end Coverage.Direct
