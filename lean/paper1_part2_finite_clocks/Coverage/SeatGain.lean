import Coverage.SeatPay
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable (w : StopWalk d x p s a)

theorem seat_gain_of (P : type_of% @seat_pay) (A : type_of% @seat_low)
    (T0 : type_of% @stop_total) :
    ∀ {d x p k a t s r : ℕ}, ∀ w : StopWalk d x p s a, Odd d → a≤r^2 → 0<r →
      s+96*r^2≤t → t≤k → stopSum w k s ≤ 4*stopOver w k t r := by
  intro d x p k a t s r w hd ha hr ht hk
  have hs : s+80*r^2+10*r≤k := by
    linarith only [ht,hk,Nat.le_self_pow (by decide : (2:ℕ)≠0) r,Nat.zero_le r]
  have hu := A w hd ha hs
  have hp (n : ℕ) (hn : n ∈ range (80*r^2)) :
      stopSum w k s≤r*lowSeats w k (s+n) r+2*stopOver w k t r := by
    have hn' := mem_range.mp hn
    rw [←(T0 w hd (le_refl s) (by omega : s+n≤k)).1]
    exact (P w k (s+n) r).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (stop_more w T0 hd (by omega) (by omega) hk r)) _)
  have he := sum_le_sum hp
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,←mul_sum,sum_const,
    card_range,smul_eq_mul] at he
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<40*r^2)
  linarith only [he,Nat.mul_le_mul_left r hu]

theorem seat_gain (hd : Odd d) (ha : a≤r^2) (hr : 0<r)
    (ht : s+96*r^2≤t) (hk : t≤k) : stopSum w k s ≤ 4*stopOver w k t r :=
  seat_gain_of seat_pay seat_low stop_total w hd ha hr ht hk

end
end Coverage.Shade
