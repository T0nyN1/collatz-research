import Coverage.SeatRaise
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem gap_iter_of (R : type_of% @seat_raise) (T0 : type_of% @stop_total) :
    ∀ {d x p k m t s r : ℕ}, ∀ w : StopWalk d x p s 0, Odd d → 0<r → m≤r →
    s+m*(96*r^2)≤t → t≤k → stopSum w k s ≤ 4^m*stopOver w k t (m*r) := by
  intro d x p k m t s r w hd hr hm ht hk
  induction m generalizing t with
  | zero =>
    have he := stop_more w T0 hd (by omega : s≤s) (by omega : s≤t) hk 0
    simpa [stopSum,stopOver] using he
  | succ m ih =>
    rw [Nat.succ_mul,←add_assoc] at ht
    have h1 := ih (by omega) le_rfl (by omega)
    have hv : m*r≤r^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ (by omega)
    have h2 := R w hd hv hr (by omega) ht hk
    rw [pow_succ,Nat.succ_mul,mul_assoc]
    exact h1.trans (Nat.mul_le_mul_left _ h2)

theorem gap_iter (w : StopWalk d x p s 0) (hd : Odd d) (hr : 0<r) (hm : m≤r)
    (ht : s+m*(96*r^2)≤t) (hk : t≤k) : stopSum w k s ≤ 4^m*stopOver w k t (m*r) :=
  gap_iter_of seat_raise stop_total w hd hr hm ht hk

end
end Coverage.Shade
