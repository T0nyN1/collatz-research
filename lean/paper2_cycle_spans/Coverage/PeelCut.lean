import Coverage.PeelPay
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem peel_cut_of (P : type_of% @peel_pay)
    {x c d e k : ℕ} (hx : LeastBad x)
    (he : 0<e) (hk : 0<k) (hm : x=c+2^d*4^e*k) :
    F d c≠1 ∧ F d c≠2 := by
  have hl : c+2^d*3^e*k<x := by
    rw [hm]
    exact Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (by decide : 3<4) he.ne') (by positivity)) hk) _
  have hf : ¬(F d c=1 ∨ F d c=2) := by
    intro ht
    obtain ⟨a,_,ha,hg⟩ := P ht he hk
      (show RollHit x (c+2^d*4^e*k) by rw [←hm];exact RollHit.refl _) hl
    exact ha.not_ge (hx.2 a (RollHit.bad hg hx.1))
  exact not_or.mp hf

theorem peel_cut {x c d e k : ℕ} (hx : LeastBad x)
    (he : 0<e) (hk : 0<k) (hm : x=c+2^d*4^e*k) :
    F d c≠1 ∧ F d c≠2 :=
  peel_cut_of peel_pay hx he hk hm

end
end Coverage.Direct
