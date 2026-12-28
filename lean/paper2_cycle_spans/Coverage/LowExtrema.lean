import Coverage.LowOrder
import Coverage.ArcTicks
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

theorem low_extrema_of (O : type_of% @low_order) {x z p q : ℕ}
    (hz : 0<z) (c : ArcClock z p q) (hq : 1<q)
    (h : ∀ r, x≤arcOdd z r ∧ arcOdd z r<2*x) :
    ∃ i j, arcOdd z j < 2*arcOdd z i ∧
      ∀ k, 0<k → k<q → lowLen z j k=lowLen z i k+1 := by
  have hq' : 0<q := by omega
  have hs : (range q).Nonempty := ⟨0,mem_range.mpr hq'⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range q) (arcOdd z) hs
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range q) (arcOdd z) hs
  have hmin' (r : ℕ) : arcOdd z i≤arcOdd z r := by
    simpa only [c.period.map_mod_nat r] using hmin (r%q) (mem_range.mpr (Nat.mod_lt _ hq'))
  have hmax' (r : ℕ) : arcOdd z r≤arcOdd z j := by
    simpa only [c.period.map_mod_nat r] using hmax (r%q) (mem_range.mpr (Nat.mod_lt _ hq'))
  have lt : arcOdd z i<arcOdd z j := by
    by_contra! hn
    have he : arcOdd z 0=arcOdd z 1 := by
      have := hmin' 0
      have := hmax' 0
      have := hmin' 1
      have := hmax' 1
      omega
    have := c.unique 0 hq' 1 hq he
    omega
  have all (r k : ℕ) : LowBand x z r k := fun _ _ => h _
  refine ⟨i,j,by have := h i;have := h j;omega,?_⟩
  intro k hk hkq
  have hit : i<q := mem_range.mp hi
  have hjt : j<q := mem_range.mp hj
  obtain ⟨l,hl,hn,he⟩ : ∃ l, l<q ∧ l≠i ∧ arcOdd z (l+k)=arcOdd z i := by
    by_cases hki : k ≤ i
    · exact ⟨i-k,by omega,by omega,by rw [Nat.sub_add_cancel hki]⟩
    exact ⟨i+q-k,by omega,by omega,by rw [Nat.sub_add_cancel (show k ≤ i+q by omega),c.period i]⟩
  have hil : arcOdd z i<arcOdd z l :=
    lt_of_le_of_ne (hmin' l) (fun e => hn (c.unique l hl i hit e.symm))
  have hlj : lowLen z l k≤lowLen z j k := by
    rcases (hmax' l).eq_or_lt with hh|hh
    · rw [c.unique l hl j hjt hh]
    exact (O hz hh k (all _ _) (all _ _)).2.2.1
  have hb := O hz lt k (all _ _) (all _ _)
  have hc := O hz hil k (all _ _) (all _ _)
  have hn' : lowLen z i k ≠ lowLen z l k := by
    intro eq
    have ht := hc.1
    unfold lowLift at ht
    rw [eq,he] at ht
    exact (hmin' (i+k)).not_gt ((Nat.mul_lt_mul_left (show 0 < (2:ℕ)^lowLen z l k by positivity)).mp ht)
  omega

theorem low_extrema {x z p q : ℕ} (hz : 0<z) (c : ArcClock z p q) (hq : 1<q)
    (h : ∀ r, x≤arcOdd z r ∧ arcOdd z r<2*x) :
    ∃ i j, arcOdd z j < 2*arcOdd z i ∧
      ∀ k, 0<k → k<q → lowLen z j k=lowLen z i k+1 :=
  low_extrema_of low_order hz c hq h

end
end Coverage.Direct
