import Coverage.ClockSafe
import Coverage.ClockTariff
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

def spilled (d x p k n : ℕ) := skewed d x p k n ∧ ¬late d x p k n

theorem index_price (s : Finset ℕ) : s.card^2 ≤ 2*∑ i ∈ s, (i+1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have hn : a∉s := fun ha => (h a ha).false
    have hs : s ⊆ range a := fun i hi => mem_range.mpr (h _ hi)
    have hc := card_le_card hs
    rw [card_range] at hc
    rw [card_insert_of_notMem hn,sum_insert hn]
    linarith

theorem clock_spill_of (S : type_of% @clock_safe) (T0 : type_of% @clock_tariff) :
    ∀ {d k m : ℕ}, Odd d → k≤2^m → ∀ x p,
    (hits (spilled d x p k) k)^2 ≤ 4*priceAt d p m*3^k := by
  intro d k m hd hk x p
  let s := (range (2^k)).filter (spilled d x p k)
  have hd' : 0<d := by rw [Nat.odd_iff] at hd;omega
  have hc (n : ℕ) (hn : n ∈ s) : n+1 ≤ priceAt d p m*costPair d x p k n := by
    obtain ⟨_,hs,he⟩ := mem_filter.mp hn
    exact Nat.succ_le_of_lt (lt_of_not_ge fun h => he (S hd' hk h hs))
  have hu : ∑ n ∈ range (2^k),costPair d x p k n=2*3^k := by
    have he (n : ℕ) : d*(n+p)+x=d*n+(d*p+x) := by ring
    simp only [costPair,he,sum_add_distrib,T0 hd,two_mul]
  have hs : ∑ n ∈ s,costPair d x p k n≤2*3^k :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans_eq hu
  have hv := sum_le_sum hc
  rw [←mul_sum] at hv
  exact (index_price s).trans ((Nat.mul_le_mul_left _ (hv.trans
    (Nat.mul_le_mul_left _ hs))).trans_eq (by ring))

theorem clock_spill (hd : Odd d) (hk : k≤2^m) (x p : ℕ) :
    (hits (spilled d x p k) k)^2 ≤ 4*priceAt d p m*3^k :=
  clock_spill_of clock_safe clock_tariff hd hk x p

end
end Coverage.Shade
