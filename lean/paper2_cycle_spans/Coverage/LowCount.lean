import Coverage.LowSum
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

theorem low_count_of (S : type_of% @low_sum) {x z m : ℕ} (hz : 0<z) (hx : x≤3^m)
    (h : LowBand x z 0 (2*m+1)) :
    ∃ i j, i<j ∧ j≤m+1 ∧ arcOdd z i=arcOdd z j := by
  by_contra! hn
  let s := range (m+2)
  have hs (i : ℕ) (hi : i∈s) : i≤m+1 := by
    have hi' : i<m+2 := mem_range.mp hi
    omega
  have all (i : ℕ) (hi : i∈s) : LowBand x z i m := by
    intro r hr
    have := h (i+r) (by have := hs i hi;omega)
    simpa only [zero_add] using this
  have inj {i j : ℕ} (hi : i∈s) (hj : j∈s) (he : arcOdd z i=arcOdd z j) : i=j := by
    rcases lt_trichotomy i j with hlt|heq|hgt
    · exact False.elim (hn i j hlt (hs _ hj) he)
    · exact heq
    exact False.elim (hn j i hgt (hs _ hi) he.symm)
  obtain ⟨a,ha,hmin⟩ := exists_min_image s (arcOdd z) ⟨0,mem_range.mpr (by omega)⟩
  let b := lowTotal z m a
  have hm : Set.MapsTo (lowTotal z m) ↑s ↑(Icc b (b+m)) := by
    intro i hi
    apply mem_Icc.mpr
    rcases (hmin i hi).eq_or_lt with he|hl
    · rw [←inj ha hi he]
      exact ⟨le_rfl,by unfold b;omega⟩
    have hv := S hz hl (all _ ha) (all _ hi) hx
    exact ⟨hv.1.le,hv.2⟩
  have hc : (Icc b (b+m)).card<s.card := by unfold s;rw [Nat.card_Icc,card_range];omega
  obtain ⟨i,hi,j,hj,hd,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  rcases lt_trichotomy (arcOdd z i) (arcOdd z j) with hlt|heq|hgt
  · exact (S hz hlt (all i hi) (all j hj) hx).1.ne he
  · exact hd (inj hi hj heq)
  exact (S hz hgt (all j hj) (all i hi) hx).1.ne he.symm

theorem low_count {x z m : ℕ} (hz : 0<z) (hx : x≤3^m) (h : LowBand x z 0 (2*m+1)) :
    ∃ i j, i<j ∧ j≤m+1 ∧ arcOdd z i=arcOdd z j :=
  low_count_of low_sum hz hx h

end
end Coverage.Direct
