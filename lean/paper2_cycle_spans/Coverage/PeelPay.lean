import Coverage.PeelStep
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem peel_pay_of (R : type_of% @peel_step) (J : type_of% @RollHit.trans)
    {x c d e k : ℕ} (ht : F d c=1 ∨ F d c=2)
    (he : 0<e) (hk : 0<k) (hx : RollHit x (c+2^d*4^e*k))
    (hl : c+2^d*3^e*k<x) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a := by
  exact ⟨_,by positivity,hl,J hx ⟨_,_,(R ht he hk).1⟩⟩

theorem peel_pay {x c d e k : ℕ} (ht : F d c=1 ∨ F d c=2)
    (he : 0<e) (hk : 0<k) (hx : RollHit x (c+2^d*4^e*k))
    (hl : c+2^d*3^e*k<x) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a :=
  peel_pay_of peel_step RollHit.trans ht he hk hx hl

end
end Coverage.Direct
