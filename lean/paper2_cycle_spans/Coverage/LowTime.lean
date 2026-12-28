import Coverage.LowLeave
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem low_time_of (A : type_of% @arc_time) (C : type_of% @low_clock)
    {x n : ℕ} (hn : 0<n) (ho : n%2=1) :
    ∀ k, LowBand x n 0 k → arcTick n k≤2*k := by
  intro k
  induction k with
  | zero =>
    intro _
    have h₀ : arcTick n 0=0 := arc_unique hn rfl ho
    omega
  | succ k ih =>
    intro hb
    have hk := ih (hb.shrink (by omega))
    have hv := hb k (by omega)
    have hw := hb (k+1) le_rfl
    rw [Nat.zero_add] at hv hw
    have ht := (A hn k).2.2.2
    have hl : arcLen n k≤2 := by
      by_contra! h
      have h₁ : 8≤2^arcLen n k := Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) (show 3≤_ by omega)
      have h₂ := Nat.mul_le_mul h₁ hw.1
      omega
    have hc := (C hn k 1).1
    change arcTick n k+arcLen n k=arcTick n (k+1) at hc
    omega

theorem low_time {x n : ℕ} (hn : 0<n) (ho : n%2=1)
    (k : ℕ) (hb : LowBand x n 0 k) : arcTick n k≤2*k :=
  low_time_of arc_time low_clock hn ho k hb

end
end Coverage.Direct
