import Coverage.LowClock
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem low_gap_law_of (A : type_of% @low_clock) {z i j d q : ℕ} (hz : 0<z)
    (hd : 2*arcOdd z i=arcOdd z j+d)
    (hc : ∀ k, 0<k → k<q → lowLen z j k=lowLen z i k+1) :
    ∀ k, 0<k → k≤q →
      2*lowLift z i k=lowLift z j k+3^k*d+3^(k-1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro hq
    rw [(A hz i k).2.2,(A hz j k).2.2]
    cases k with
    | zero =>
      simp only [lowLen,lowLift,Nat.add_zero,Nat.sub_self,pow_zero,one_mul]
      omega
    | succ b =>
      have hs := ih (by omega) (by omega)
      rw [hc (b+1) (by omega) (by omega),pow_succ' 2,Nat.add_sub_cancel]
      rw [Nat.add_sub_cancel] at hs
      rw [pow_succ' 3 (b+1),pow_succ' 3 b]
      rw [pow_succ' 3 b] at hs
      linarith only [hs]

theorem low_gap_law {z i j d q : ℕ} (hz : 0<z) (hd : 2*arcOdd z i=arcOdd z j+d)
    (hc : ∀ k, 0<k → k<q → lowLen z j k=lowLen z i k+1) (k : ℕ) (hk : 0<k) (hq : k≤q) :
    2*lowLift z i k=lowLift z j k+3^k*d+3^(k-1) :=
  low_gap_law_of low_clock hz hd hc k hk hq

end
end Coverage.Direct
