import Coverage.SeatWindow
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable (w : StopWalk d x p s a)

theorem seat_charge (T0 : type_of% @stop_total) (hd : Odd d) (hk : s+i+L≤k) (j : ℕ) :
    (∑ n ∈ range L,stopMoves w k (s+n+i) j)≤2*stopSum w k s := by
  have hm := (T0 w hd (by omega : s≤s+i) hk).2.2 j
  have he := stopOver_le w k (s+i+L) j
  have ht := (T0 w hd (le_refl s) (by omega : s+(i+L)≤k)).1
  rw [←add_assoc] at ht
  have hh (n : ℕ) : s+n+i=s+i+n := by omega
  simp only [hh]
  omega

theorem seat_area_of (W : type_of% @seat_window) (T0 : type_of% @stop_total) :
    ∀ {d x p k a j s L : ℕ}, ∀ w : StopWalk d x p s a, Odd d → 0<j →
    s+L+waitSpan (a+j)≤k →
    (∑ n ∈ range L,seatCount w k (s+n) j) ≤ 4*waitSpan (a+j)*stopSum w k s := by
  intro d x p k a j s L w hd hj hk
  have hh := sum_le_sum (s:=range L) fun n hn =>
    W (t:=s+n) (k:=k) w hd (by omega) hj (by have := mem_range.mp hn;omega)
  apply hh.trans
  rw [←mul_sum,sum_comm]
  have hu := sum_le_sum (s:=range (waitSpan (a+j))) fun i hi =>
    seat_charge (k:=k) (i:=i) (L:=L) w T0 hd (by have := mem_range.mp hi;omega) j
  rw [sum_const,card_range,smul_eq_mul] at hu
  exact (Nat.mul_le_mul_left 2 hu).trans_eq (by ring)

theorem seat_area (hd : Odd d) (hj : 0<j) (hk : s+L+waitSpan (a+j)≤k) :
    (∑ n ∈ range L,seatCount w k (s+n) j) ≤ 4*waitSpan (a+j)*stopSum w k s :=
  seat_area_of seat_window stop_total w hd hj hk

end
end Coverage.Shade
