import Coverage.RecutPrice
import Coverage.RecutPay
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem recut_high_of (P : type_of% @recut_price) (A : type_of% @recut_pay)
    {x J s d i h j : ℕ}
    (m : RecutMin x J) (hd : 2≤d) (hb : RollHit x d)
    (ht : F (J-s) (3^s*d-1)=1) (hs : s≤J) (hj : j≤s)
    (he : F i (3^s*d-1)=F h (3^(s-j)*d-1)) (hp : 2<F i (3^s*d-1)) : i+j≤h := by
  obtain ⟨hi,hu⟩ := A ht he hp
  have := P (k:=s-j) m hd (Or.inr ⟨hb,hu⟩)
  omega

theorem recut_high {x J s d i h j : ℕ}
    (m : RecutMin x J) (hd : 2≤d) (hb : RollHit x d)
    (ht : F (J-s) (3^s*d-1)=1) (hs : s≤J) (hj : j≤s)
    (he : F i (3^s*d-1)=F h (3^(s-j)*d-1)) (hp : 2<F i (3^s*d-1)) : i+j≤h :=
  recut_high_of recut_price recut_pay m hd hb ht hs hj he hp

end
end Coverage.Direct
