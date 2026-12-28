import Coverage.ArcTicks
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

def ArcWidePair (x p q k : ℕ) : Prop :=
  ∃ i < p, ∃ j < p, F i x%2 = 1 ∧ F j x%2 = 1 ∧
    q*j+p*odds i x+p ≤ q*i+p*odds j x+k

structure ArcLevelsData (x p q k : ℕ) (H : ℕ → ℕ) : Prop where
  bound : ∀ i, H i+k < p
  base : ∃ i < q, H i=0
  period : Function.Periodic H q
  update : ∀ i, H (i+1)+p = H i+q*arcLen x i

theorem arc_levels {x p q k : ℕ} (c : ArcClock x p q) (hq : 0 < q) (ht : ¬ ArcWidePair x p q k) :
    ∃ H, ArcLevelsData x p q k H := by
  let f := fun i => (q:ℤ)*arcTick x i-(p:ℤ)*i
  have hf : Function.Periodic f q := by
    intro i
    unfold f
    rw [c.jump]
    push_cast
    ring
  obtain ⟨j,hj,hmin⟩ := exists_min_image (range q) f (nonempty_range_iff.mpr hq.ne')
  rw [mem_range] at hj
  have hl (i : ℕ) : f j ≤ f i := by
    rw [←hf.map_mod_nat i]
    exact hmin _ (mem_range.mpr (Nat.mod_lt i hq))
  let H := fun i => (f i-f j).toNat
  have hd (i) : (H i:ℤ) = f i-f j := Int.toNat_of_nonneg (sub_nonneg.mpr (hl i))
  have hp : Function.Periodic H q := by intro i;unfold H;rw [hf i]
  refine ⟨H,?_,⟨j,hj,by simp [H]⟩,hp,?_⟩
  · suffices hm : ∀ i < q, H i+k < p from fun i => by
      rw [←hp.map_mod_nat i]
      exact hm _ (Nat.mod_lt i hq)
    intro i hi
    by_contra! hn
    apply ht
    refine ⟨_,(c.before _).mpr hi,_,(c.before _).mpr hj,c.odd i,c.odd j,?_⟩
    rw [c.atTick,c.atTick]
    have he := hd i
    unfold f at he
    have hk : (q:ℤ)*arcTick x j+p*i+p ≤ q*arcTick x i+(p:ℤ)*j+k := by
      linarith only [he,show (p:ℤ) ≤ H i+k by exact_mod_cast hn]
    exact_mod_cast hk
  intro i
  have hi : arcTick x i ≤ arcTick x (i+1) := by
    by_contra! h
    have he := arc_before (x:=x) h.le
    rw [c.atTick,c.atTick] at he
    omega
  have h : (H (i+1):ℤ)+p = H i+(q:ℤ)*arcLen x i := by
    rw [hd,hd]
    unfold f arcLen
    rw [Nat.cast_sub hi]
    push_cast
    ring
  exact_mod_cast h
end
end Coverage.Direct
