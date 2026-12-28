import Coverage.StopTotal
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable (w : StopWalk d x p s a)

def seatAt (t j n : ℕ) := if atStop w t n=j then 1 else 0
def seatCount (k t j : ℕ) := ∑ n ∈ range (2^k), seatAt w t j n

theorem seat_const (ht : s≤t) (hj : 0<j) (he : atStop w t n=j)
    (h0 : (∑ i ∈ range L,moveOut w (t+i) j n)=0) :
    ∀ i ≤ L, weightGap d x p (t+i) n=a+j := by
  have hstay (i : ℕ) (hi : i ≤ L) : atStop w (t+i) n=j := by
    induction i with
    | zero => exact he
    | succ i ih =>
      have hg := ih (by omega)
      have hx := single_le_sum (f:=fun i => moveOut w (t+i) j n)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
      unfold moveOut moveAt at hx h0
      rw [h0,hg] at hx
      rw [←Nat.add_assoc]
      split at hx <;> omega
  intro i hi
  have hu := hstay i hi
  rw [stop_value w (by omega : s≤t+i) (by omega : 0<atStop w (t+i) n),hu]

theorem seat_escape_of (E : type_of% @dwell_exit) :
    ∀ {d x p n a j t s : ℕ}, ∀ w : StopWalk d x p s a, Odd d → s≤t → 0<j →
    seatAt w t j n ≤ (∑ i ∈ range (waitSpan (a+j)),moveOut w (t+i) j n)+
      ∑ i ∈ range (waitSpan (a+j)),moveOut w (t+i) j (n+2^t) := by
  intro d x p n a j t s w hd ht hj
  unfold seatAt
  split
  next he =>
    have hx : atStop w t (n+2^t)=j := (stop_period w ht n).trans he
    by_contra! h
    have h1 := seat_const w (n:=n) (L:=waitSpan (a+j)) ht hj he (by omega)
    have h2 := seat_const w (L:=waitSpan (a+j)) ht hj hx (by omega)
    exact E hd (by positivity) h1 h2
  exact Nat.zero_le _

theorem seat_escape (hd : Odd d) (ht : s≤t) (hj : 0<j) :
    seatAt w t j n ≤ (∑ i ∈ range (waitSpan (a+j)),moveOut w (t+i) j n)+
      ∑ i ∈ range (waitSpan (a+j)),moveOut w (t+i) j (n+2^t) :=
  seat_escape_of dwell_exit w hd ht hj

end
end Coverage.Shade
