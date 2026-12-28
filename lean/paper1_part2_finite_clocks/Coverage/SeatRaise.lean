import Coverage.SeatGain
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem seat_raise_of (R : type_of% @stop_reset) (G : type_of% @seat_gain) :
    ∀ {d x p k a t s u r : ℕ}, ∀ w : StopWalk d x p s 0, Odd d → a≤r^2 → 0<r →
    s≤t → t+96*r^2≤u → u≤k → stopOver w k t a ≤ 4*stopOver w k u (a+r) := by
  intro d x p k a t s u r w hd ha hr ht hu hk
  obtain ⟨y,h0,h1⟩ := R w ht a
  have he : stopOver w k t a = stopSum y k t := by
    unfold stopOver stopSum
    exact sum_congr rfl (fun n _ => (h0 n).symm)
  rw [he]
  apply (G y hd ha hr hu hk).trans
  apply Nat.mul_le_mul_left
  unfold stopOver
  apply sum_le_sum
  intro n _
  have := h1 u (by omega) n
  omega

theorem seat_raise (w : StopWalk d x p s 0) (hd : Odd d) (ha : a≤r^2) (hr : 0<r)
    (ht : s≤t) (hu : t+96*r^2≤u) (hk : u≤k) :
    stopOver w k t a ≤ 4*stopOver w k u (a+r) :=
  seat_raise_of stop_reset seat_gain w hd ha hr ht hu hk

end
end Coverage.Shade
