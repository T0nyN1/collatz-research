import Coverage.RangeFrequent
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

set_option exponentiation.threshold 1500

def ExtFourHigh (w y : ℕ) : Prop := 769*w<256*y ∧ (w≤4*10^1211 → 4*w<y)
def ExtFourLow (w y : ℕ) : Prop := ¬ExtFourHigh w y
def ExtFourPeak (w z K : ℕ) : Prop := ∃ i≤K, F i z%2=1 ∧ ExtFourHigh w (F i z)

theorem ext_four_under {w y : ℕ} (h : ExtFourLow w y) : y≤4*w := by
  by_contra! he
  exact h ⟨by omega,fun _ => he⟩

theorem ext_four_fork_of (R : type_of% @odd_fan_run) (A : type_of% @arc_time)
    {x z L : ℕ} (hz : 0<z) (ho : z%2=1)
    (hn : ¬RangeJoin x z (2*L+1)) (hh : ¬ExtFourPeak x z (2*L)) :
    (∀ i≤L, x≤arcOdd z i ∧ ExtFourLow x (arcOdd z i)) ∧ (∀ i<L, arcLen z i≤2) := by
  have bound (i) (hi : arcTick z i≤2*L) : x≤arcOdd z i ∧ ExtFourLow x (arcOdd z i) := by
    constructor
    · by_contra! he
      exact hn ⟨arcOdd z i,posF hz _,he,arcTick z i,by omega,0,by decide,rfl⟩
    exact fun h => hh ⟨_,hi,(A hz i).2.1,h⟩
  have step (i) (hi : i<L) (ht : arcTick z i≤2*i) : arcLen z i≤2 := by
    by_contra! he
    have hv := ext_four_under (bound i (by omega)).2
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

theorem ext_four_fork
    {x z L : ℕ} (hz : 0<z) (ho : z%2=1)
    (hn : ¬RangeJoin x z (2*L+1)) (hh : ¬ExtFourPeak x z (2*L)) :
    (∀ i≤L, x≤arcOdd z i ∧ ExtFourLow x (arcOdd z i)) ∧ (∀ i<L, arcLen z i≤2) :=
  ext_four_fork_of odd_fan_run arc_time hz ho hn hh
end
end Coverage.Direct
