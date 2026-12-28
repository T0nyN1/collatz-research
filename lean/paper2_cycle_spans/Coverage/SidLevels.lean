import Coverage.ArcLift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Finset

def SidSpan (x p q k : ℕ) : Prop :=
  ∀ i < p, ∀ j < p, F i x%2 = 1 → F j x%2 = 1 →
    q*i+p*odds j x+k ≤ q*j+p*odds i x+2*q

structure SidLevelsData (x p q k : ℕ) (H : ℕ → ℕ) : Prop where
  bound : ∀ i, H i+k ≤ 2*q
  base : ∃ i < q, H i=0
  period : Function.Periodic H q
  update : ∀ i, H (i+1)+p = H i+q*arcLen x i

theorem sid_levels {x p q k : ℕ} (c : ArcClock x p q) (hq : 0 < q) (ht : SidSpan x p q k) :
    ∃ H, SidLevelsData x p q k H := by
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
  · suffices hm : ∀ i < q, H i+k ≤ 2*q from fun i => by
      rw [←hp.map_mod_nat i]
      exact hm _ (Nat.mod_lt i hq)
    intro i hi
    have hn := ht _ ((c.before i).mpr hi) _ ((c.before j).mpr hj) (c.odd i) (c.odd j)
    rw [c.atTick,c.atTick] at hn
    have he := hd i
    unfold f at he
    have hk : (q:ℤ)*arcTick x i+p*j+k ≤ q*arcTick x j+(p:ℤ)*i+2*q := by exact_mod_cast hn
    exact_mod_cast (by linarith only [he,hk] : (H i:ℤ)+k ≤ 2*q)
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

theorem sid_carry {x p q k : ℕ} {H : ℕ → ℕ} (d : SidLevelsData x p q k H)
    (hl : q < p) (hu : p < 2*q) (i : ℕ) :
    arcRank q H (i+1) = arcJump p q (arcRank q H i) ∧
    arcBit q H (i+1)+arcDeg p q (arcRank q H i) = arcBit q H i+arcLen x i := by
  have hq : 0 < q := by omega
  have hm (s : ℕ) : arcRank q H s+q*arcBit q H s=H s := Nat.mod_add_div _ _
  have hh (s : ℕ) : arcRank q H s < q := Nat.mod_lt _ hq
  obtain ⟨he,hj,_⟩ := arc_jump_div hl hu (hh i)
  have h : arcRank q H (i+1)+q*(arcBit q H (i+1)+arcDeg p q (arcRank q H i)) =
      arcJump p q (arcRank q H i) + q*(arcBit q H i+arcLen x i) := by
    rw [Nat.mul_add,Nat.mul_add]
    have := hm i
    have := hm (i+1)
    have := d.update i
    omega
  have ht := congrArg (fun z => z%q) h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
     Nat.mod_eq_of_lt (hh (i+1)),Nat.mod_eq_of_lt hj] at ht
  rw [ht] at h
  exact ⟨ht,Nat.mul_left_cancel hq (Nat.add_left_cancel h)⟩
end
end Coverage.Direct
