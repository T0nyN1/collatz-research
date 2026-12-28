import Coverage.SeatEscape
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable (w : StopWalk d x p s a)

theorem move_period (ht : s≤t) (hk : t<k) (j n : ℕ) :
    moveOut w t j (n+2^k)=moveOut w t j n := by
  unfold moveOut
  rw [binary_period (atStop w t) (stop_period w ht) hk.le,
    binary_period (atStop w (t+1)) (stop_period w (by omega)) hk]

theorem seat_window_of (E : type_of% @seat_escape) (P : type_of% @stop_period_sum) :
    ∀ {d x p k a j t s : ℕ}, ∀ w : StopWalk d x p s a, Odd d → s≤t → 0<j →
    t+waitSpan (a+j)≤k →
    seatCount w k t j ≤ 2*∑ i ∈ range (waitSpan (a+j)),stopMoves w k (t+i) j := by
  intro d x p k a j t s w hd ht hj hk
  have hh := sum_le_sum (s:=range (2^k)) (fun n _ => E (n:=n) w hd ht hj)
  unfold seatCount
  apply hh.trans
  rw [sum_add_distrib,sum_comm,sum_comm (s:=range (2^k)),two_mul]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  have hx := mem_range.mp hi
  exact P (moveOut w (t+i) j) (move_period w (by omega) (k:=k) (by omega) j) le_rfl _

theorem seat_window (hd : Odd d) (ht : s≤t) (hj : 0<j) (hk : t+waitSpan (a+j)≤k) :
    seatCount w k t j ≤ 2*∑ i ∈ range (waitSpan (a+j)),stopMoves w k (t+i) j :=
  seat_window_of seat_escape stop_period_sum w hd ht hj hk

end
end Coverage.Shade
