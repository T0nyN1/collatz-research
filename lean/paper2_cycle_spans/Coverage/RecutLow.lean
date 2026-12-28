import Coverage.RecutPrice
import Coverage.RecutPay
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem recut_low_of (P : type_of% @recut_price) (A : type_of% @recut_pay)
    {x J s d i h j : ℕ}
    (m : RecutMin x J) (hd : 2≤d) (hb : RollHit x (3^s*d-1))
    (ht : F (J-s) d=1) (hs : s≤J) (hj : j≤s)
    (he : F i d=F h (3^j*d)) (hp : 2<F i d) : i+j≤h := by
  obtain ⟨hi,hu⟩ := A ht he hp
  have hz : 2≤3^j*d := le_trans hd (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : RollHit x (3^(s-j)*(3^j*d)-1) := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
    exact hb
  have := P (k:=s-j) m hz (Or.inl ⟨hc,hu⟩)
  omega

theorem recut_low {x J s d i h j : ℕ}
    (m : RecutMin x J) (hd : 2≤d) (hb : RollHit x (3^s*d-1))
    (ht : F (J-s) d=1) (hs : s≤J) (hj : j≤s)
    (he : F i d=F h (3^j*d)) (hp : 2<F i d) : i+j≤h :=
  recut_low_of recut_price recut_pay m hd hb ht hs hj he hp

end
end Coverage.Direct
