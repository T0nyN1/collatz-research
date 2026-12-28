import Coverage.LowOrder
import Coverage.LowSplit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset
def lowTotal (z m i : ℕ) := ∑ r ∈ range m, lowLen z i (r+1)

theorem low_sum_of (O : type_of% @low_order) (S : type_of% @low_split)
    {x z i j m : ℕ} (hz : 0<z) (h : arcOdd z i<arcOdd z j)
    (hi : LowBand x z i m) (hj : LowBand x z j m) (hx : x≤3^m) :
    lowTotal z m i<lowTotal z m j ∧ lowTotal z m j≤lowTotal z m i+m := by
  have all (r : ℕ) (hr : r≤m) := (O hz h r (hi.shrink hr) (hj.shrink hr)).2.2
  have sharp : ∃ r ∈ range m, lowLen z i (r+1)<lowLen z j (r+1) := by
    by_contra! hs
    have he (k : ℕ) (hk : k≤m) : lowLen z i k=lowLen z j k := by
      cases k with
      | zero => simp [lowLen]
      | succ r => exact le_antisymm (all _ hk).1 (hs r (mem_range.mpr hk))
    obtain ⟨ho,hd⟩ := S hz h he
    have hl := Nat.le_of_dvd (by omega : 0<arcOdd z (j+m)-arcOdd z (i+m)) hd
    have hv := hi m le_rfl
    have hu := hj m le_rfl
    omega
  unfold lowTotal
  refine ⟨sum_lt_sum (fun r hr => (all _ (mem_range.mp hr)).1) sharp,?_⟩
  calc
    _ ≤ ∑ r ∈ range m, (lowLen z i (r+1)+1) :=
      sum_le_sum fun _ hr => (all _ (mem_range.mp hr)).2
    _ = _ := by simp [sum_add_distrib]

theorem low_sum {x z i j m : ℕ} (hz : 0<z) (h : arcOdd z i<arcOdd z j)
    (hi : LowBand x z i m) (hj : LowBand x z j m) (hx : x≤3^m) :
    lowTotal z m i<lowTotal z m j ∧ lowTotal z m j≤lowTotal z m i+m :=
  low_sum_of low_order low_split hz h hi hj hx

end
end Coverage.Direct
