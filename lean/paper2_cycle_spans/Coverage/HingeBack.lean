import Coverage.HingeWalk
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem hinge_back_of (W : type_of% @hinge_walk) (U : type_of% @flank_back)
    {x L c a b d e y u z v j p : ℕ}
    (A : HitLine j a b y u) (B : HitLine j d e z v) (hp : j+p≤c)
    (h : Band x L p a b d e) : Band x L c y u z v := by
  intro n t ht
  have := h n (U ht (W A n) (W B n))
  omega

theorem hinge_back {x L c a b d e y u z v j p : ℕ}
    (A : HitLine j a b y u) (B : HitLine j d e z v) (hp : j+p≤c)
    (h : Band x L p a b d e) : Band x L c y u z v :=
  hinge_back_of hinge_walk flank_back A B hp h

end
end Coverage.Direct
