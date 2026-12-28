import Coverage.SeatArea
import Coverage.DwellSum
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable (w : StopWalk d x p s a)

def lowSeats (k t r : ℕ) := ∑ i ∈ range (2*r),seatCount w k t (i+1)

theorem seat_low_of (A : type_of% @seat_area) (D : type_of% @dwell_sum) :
    ∀ {d x p k a s r L : ℕ}, ∀ w : StopWalk d x p s a, Odd d → a≤r^2 → s+L+10*r≤k →
    (∑ n ∈ range L,lowSeats w k (s+n) r) ≤ 40*r*stopSum w k s := by
  intro d x p k a s r L w hd ha hk
  have hh := D ha
  have hv (i : ℕ) (hi : i ∈ range (2*r)) : s+L+waitSpan (a+(i+1))≤k := by
    have h := single_le_sum (f:=fun i => waitSpan (a+(i+1))) (fun _ _ => Nat.zero_le _) hi
    omega
  unfold lowSeats
  rw [sum_comm]
  have ht := sum_le_sum (fun i hi => A w hd (Nat.succ_pos i) (hv i hi))
  rw [←sum_mul,←mul_sum] at ht
  apply ht.trans
  apply Nat.mul_le_mul_right
  linarith only [hh]

theorem seat_low (hd : Odd d) (ha : a≤r^2) (hk : s+L+10*r≤k) :
    (∑ n ∈ range L,lowSeats w k (s+n) r) ≤ 40*r*stopSum w k s :=
  seat_low_of seat_area dwell_sum w hd ha hk

end
end Coverage.Shade
