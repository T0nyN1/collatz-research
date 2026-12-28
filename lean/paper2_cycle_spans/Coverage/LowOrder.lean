import Coverage.LowClock
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

private theorem low_scale {a b u v x : ℕ} (hu : x≤u ∧ u<2*x) (hv : x≤v ∧ v<2*x)
    (h : 2^a*u < 2^b*v) : a≤b := by
  by_contra! hn
  have hs : b+1≤a := hn
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) hs) hu.1
  rw [pow_succ,mul_assoc] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_left hv.2 (by positivity : 0<(2:ℕ)^b)
  exact h.not_ge (h₂.le.trans h₁)

theorem low_order_of (A : type_of% @low_clock)
    {x z i j : ℕ} (hz : 0<z) (h : arcOdd z i<arcOdd z j) :
    ∀ k, LowBand x z i k → LowBand x z j k →
    lowLift z i k < lowLift z j k ∧ lowLift z j k < 2*lowLift z i k ∧
    lowLen z i k ≤ lowLen z j k ∧ lowLen z j k ≤ lowLen z i k+1 := by
  intro k
  induction k with
  | zero =>
    intro hi hj
    have hu := hi 0 le_rfl
    have hv := hj 0 le_rfl
    simp only [lowLift,lowLen,Nat.add_zero,Nat.sub_self,pow_zero,one_mul] at *
    omega
  | succ k ih =>
    intro hi hj
    obtain ⟨ha,hb,hc,hd⟩ := ih (fun r h₀ => hi r (by omega)) (fun r h₀ => hj r (by omega))
    have h₀ := Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) hc
    have h₁ := Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) hd
    rw [pow_succ'] at h₁
    have he := (A hz i k).2.2
    have hf := (A hz j k).2.2
    have hl : lowLift z i (k+1)<lowLift z j (k+1) := by omega
    have hr : lowLift z j (k+1)<2*lowLift z i (k+1) := by omega
    refine ⟨hl,hr,low_scale (hi _ le_rfl) (hj _ le_rfl) hl,?_⟩
    apply low_scale (hj _ le_rfl) (hi _ le_rfl)
    simpa only [lowLift,pow_succ',mul_assoc] using hr

theorem low_order {x z i j : ℕ} (hz : 0<z) (h : arcOdd z i<arcOdd z j)
    (k : ℕ) (hi : LowBand x z i k) (hj : LowBand x z j k) :
    lowLift z i k < lowLift z j k ∧ lowLift z j k < 2*lowLift z i k ∧
    lowLen z i k ≤ lowLen z j k ∧ lowLen z j k ≤ lowLen z i k+1 :=
  low_order_of low_clock hz h k hi hj

theorem LowBand.shrink {x z i n m : ℕ} (h : LowBand x z i n) (hm : m≤n) :
    LowBand x z i m := fun r hr => h r (by omega)

end
end Coverage.Direct
