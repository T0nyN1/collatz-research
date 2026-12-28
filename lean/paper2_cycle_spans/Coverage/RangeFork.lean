import Coverage.RangeReturn
import Coverage.FanAt
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def RangeJoin (x z K : ℕ) : Prop :=
  ∃ a, 0<a ∧ a<x ∧ ∃ i≤K, ∃ j≤1, F i z=F j a

def RangePeak (x z K : ℕ) : Prop :=
  ∃ i≤K, F i z%2=1 ∧ 3*x≤F i z

theorem range_fork_of (R : type_of% @odd_fan_run) (A : type_of% @arc_time)
    {x z L : ℕ} (hz : 0<z) (ho : z%2=1)
    (hn : ¬RangeJoin x z (2*L+1)) (hh : ¬RangePeak x z (2*L)) :
    (∀ i≤L, x≤arcOdd z i ∧ arcOdd z i<3*x) ∧ (∀ i<L, arcLen z i≤2) := by
  have bound (i) (hi : arcTick z i≤2*L) : x≤arcOdd z i ∧ arcOdd z i<3*x := by
    constructor
    · by_contra! he
      exact hn ⟨arcOdd z i,posF hz _,he,arcTick z i,by omega,0,by decide,rfl⟩
    exact lt_of_not_ge (fun h => hh ⟨_,hi,(A hz i).2.1,h⟩)
  have step (i) (hi : i<L) (ht : arcTick z i≤2*i) : arcLen z i≤2 := by
    by_contra! he
    have hv := (bound i (by omega)).2
    have hd : 8∣3*arcOdd z i+1 := by
      rw [←(A hz i).2.2.2]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 3≤arcLen z i by omega)) _
    obtain ⟨w,hw⟩ := hd
    let a := arcOdd z i/4
    have ho' : a%2=1 := by unfold a;omega
    have h₁ : arcOdd z i=oddFan 1 a := by simp only [oddFan];unfold a;omega
    refine hn ⟨a,by omega,by unfold a;omega,arcTick z i+3,by omega,1,le_rfl,?_⟩
    rw [addF]
    change F 3 (arcOdd z i)=T a
    rw [h₁]
    exact (R ho' 1).2
  have tick (i) (hi : i≤L) : arcTick z i≤2*i := by
    induction i with
    | zero => rw [range_zero hz ho]
    | succ i ih =>
      have hk := ih (by omega)
      have he := step i hi hk
      unfold arcLen at he
      omega
  exact ⟨fun i hi => bound i (by have := tick i hi;omega),fun i hi => step i hi (tick i hi.le)⟩

theorem range_fork
    {x z L : ℕ} (hz : 0<z) (ho : z%2=1)
    (hn : ¬RangeJoin x z (2*L+1)) (hh : ¬RangePeak x z (2*L)) :
    (∀ i≤L, x≤arcOdd z i ∧ arcOdd z i<3*x) ∧ (∀ i<L, arcLen z i≤2) :=
  range_fork_of odd_fan_run arc_time hz ho hn hh
end
end Coverage.Direct
