import Coverage.ArcTime
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def lowLen (z i k : ℕ) := arcTick z (i+k) - arcTick z i
def lowLift (z i k : ℕ) := 2^lowLen z i k * arcOdd z (i+k)
def LowBand (x z i m : ℕ) : Prop :=
  ∀ k ≤ m, x≤arcOdd z (i+k) ∧ arcOdd z (i+k)<2*x

theorem arc_mono {z : ℕ} (hz : 0<z) : StrictMono (arcTick z) := by
  intro i j hij
  by_contra! hn
  have hc := arc_before (x:=z) hn
  rw [(arc_tick_spec hz _).1,(arc_tick_spec hz _).1] at hc
  exact hij.not_ge hc

theorem low_clock_of (A : type_of% @arc_time) {z : ℕ} (hz : 0<z) (i k : ℕ) :
    arcTick z i+lowLen z i k=arcTick z (i+k) ∧
    lowLen z i (k+1)=lowLen z i k+arcLen z (i+k) ∧
    lowLift z i (k+1)=3*lowLift z i k+2^lowLen z i k := by
  have h₀ := (arc_mono hz).monotone (Nat.le_add_right i k)
  have h₁ : arcTick z (i+k) ≤ arcTick z (i+k+1) := (arc_mono hz).monotone (by omega)
  have ht : lowLen z i (k+1)=lowLen z i k+arcLen z (i+k) := by
    unfold lowLen arcLen
    rw [←Nat.add_assoc]
    exact (Nat.sub_add_sub_cancel h₁ h₀).symm.trans (Nat.add_comm _ _)
  refine ⟨Nat.add_sub_of_le h₀,ht,?_⟩
  unfold lowLift
  rw [ht,pow_add,mul_assoc,←Nat.add_assoc i k 1,(A hz (i+k)).2.2.2]
  ring

theorem low_clock {z : ℕ} (hz : 0<z) (i k : ℕ) :
    arcTick z i+lowLen z i k=arcTick z (i+k) ∧
    lowLen z i (k+1)=lowLen z i k+arcLen z (i+k) ∧
    lowLift z i (k+1)=3*lowLift z i k+2^lowLen z i k :=
  low_clock_of arc_time hz i k

end
end Coverage.Direct
