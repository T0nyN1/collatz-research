import Coverage.LowClock
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem low_split_of (A : type_of% @low_clock) {z i j m : ℕ} (hz : 0<z)
    (h : arcOdd z i<arcOdd z j) (hc : ∀ k≤m, lowLen z i k=lowLen z j k) :
    arcOdd z (i+m)<arcOdd z (j+m) ∧ 3^m ∣ arcOdd z (j+m)-arcOdd z (i+m) := by
  have gap (k : ℕ) (hk : k≤m) :
      lowLift z i k+3^k*(arcOdd z j-arcOdd z i)=lowLift z j k := by
    induction k with
    | zero =>
      simp only [lowLift,lowLen,Nat.add_zero,Nat.sub_self,pow_zero,one_mul]
      omega
    | succ k ih =>
      rw [(A hz i k).2.2,(A hz j k).2.2,hc k (by omega),pow_succ']
      have := ih (by omega)
      linarith only [this]
  have he := gap m le_rfl
  unfold lowLift at he
  rw [hc m le_rfl] at he
  have hp : 0<3^m*(arcOdd z j-arcOdd z i) := Nat.mul_pos (by positivity) (by omega)
  have ho : arcOdd z (i+m)<arcOdd z (j+m) :=
    (Nat.mul_lt_mul_left (show 0<(2:ℕ)^lowLen z j m by positivity)).mp (by omega)
  have hcop : Nat.Coprime (3^m) (2^lowLen z j m) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  refine ⟨ho,hcop.dvd_of_dvd_mul_left ⟨arcOdd z j-arcOdd z i,?_⟩⟩
  rw [Nat.mul_sub]
  omega

theorem low_split {z i j m : ℕ} (hz : 0<z)
    (h : arcOdd z i<arcOdd z j) (hc : ∀ k≤m, lowLen z i k=lowLen z j k) :
    arcOdd z (i+m)<arcOdd z (j+m) ∧ 3^m ∣ arcOdd z (j+m)-arcOdd z (i+m) :=
  low_split_of low_clock hz h hc

end
end Coverage.Direct
