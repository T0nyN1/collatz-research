import Coverage.ClockTogether
import Coverage.ClockFloor
import Coverage.ApClock
-- T307 (public copy): imports added (no longer provided through a pruned import chain)
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem height_from_tax (H : type_of% @clock_floor) (hn : n≤a)
    (ht : evenTax k a ≤ b) (h : priceAt d p m*b ≤ n) :
    Pay.HighAt (21*clockScale m) k a := by
  intro t hi
  have hv : 3*2^(21*clockScale m) ≤ priceAt d p m :=
    Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (tax_one k a)
  exact (Nat.mul_le_mul hv ht).trans
    ((h.trans hn).trans ((H a hi.le).trans_eq (mul_comm _ _)))

theorem price_gap (d p m : ℕ) :
    2^clockScale m*(d*p)≤priceAt d p m := by
  rw [mul_comm]
  exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by decide) (by omega))

theorem clock_safe_of (H : type_of% @clock_floor) (W : type_of% @clock_together) :
    ∀ {d x p k n m : ℕ}, 0<d → k≤2^m → priceAt d p m*costPair d x p k n≤n →
      skewed d x p k n → late d x p k n := by
  intro d x p k n m hd hk h hs
  rintro ⟨i,hi,j,hj,he⟩
  have ha : n≤d*n+x := (Nat.le_mul_of_pos_left n hd).trans (Nat.le_add_right _ _)
  have hb : d*(n+p)+x=d*n+x+d*p := by ring
  have hc : d*n+x≤d*(n+p)+x := by omega
  have ht : evenTax k (d*n+x) ≤ costPair d x p k n := Nat.le_add_right _ _
  have hv : evenTax k (d*(n+p)+x) ≤ costPair d x p k n := Nat.le_add_left _ _
  have hq := (tax_one _ _).trans ht
  have hz := (Nat.le_mul_of_pos_right _ hq).trans h
  have hp : 0<n := (show 0<priceAt d p m by unfold priceAt;positivity).trans_le hz
  have hx : Pay.Near (clockScale m) (d*n+x) (d*(n+p)+x) := by
    unfold Pay.Near
    exact Nat.mul_le_mul (Nat.le_succ _) hc
  have hy : Pay.Near (clockScale m) (d*(n+p)+x) (d*n+x) := by
    unfold Pay.Near
    rw [hb,mul_add,add_mul,one_mul]
    exact Nat.add_le_add_left ((price_gap _ _ _).trans (hz.trans ha)) _
  have ht' := W hk (hp.trans_le ha) (hp.trans_le (ha.trans hc))
    (height_from_tax H ha ht h) (height_from_tax H (ha.trans hc) hv h) hx hy
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj)) he
  exact hs (by unfold weightGap Pay.width;rw [ht'];simp)

theorem clock_safe (hd : 0<d) (hk : k≤2^m) (h : priceAt d p m*costPair d x p k n≤n)
    (hs : skewed d x p k n) : late d x p k n :=
  clock_safe_of clock_floor clock_together hd hk h hs

end
end Coverage.Shade
