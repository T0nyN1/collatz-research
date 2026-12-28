import Coverage.SeatLow
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable (w : StopWalk d x p s a)

theorem pay_stop (t r n : ℕ) :
    atStop w t n ≤ r*(∑ i ∈ range (2*r),seatAt w t (i+1) n)+2*(atStop w t n-r) := by
  by_cases hz : atStop w t n=0 ∨ 2*r<atStop w t n
  · omega
  have hh := single_le_sum (s:=range (2*r)) (f:=fun i => seatAt w t (i+1) n)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show atStop w t n-1<2*r by omega))
  have hu : seatAt w t (atStop w t n-1+1) n=1 := by
    unfold seatAt
    split <;> omega
  rw [hu] at hh
  have := Nat.le_mul_of_pos_right r hh
  omega

theorem seat_pay (k t r : ℕ) :
    stopSum w k t≤r*lowSeats w k t r+2*stopOver w k t r := by
  have hh := sum_le_sum (s:=range (2^k)) (fun n _ => pay_stop w t r n)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_comm] at hh
  exact hh

end
end Coverage.Shade
