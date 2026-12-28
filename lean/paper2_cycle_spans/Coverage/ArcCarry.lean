import Coverage.ArcLevels
import Coverage.ArcShift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def arcRank (q : ℕ) (H : ℕ → ℕ) (i : ℕ) := H i%q
def arcBit (q : ℕ) (H : ℕ → ℕ) (i : ℕ) := H i/q
def arcDeg (p q r : ℕ) : ℕ := if p ≤ q+r then 1 else 2

theorem arc_jump_div {p q r : ℕ} (hl : q < p) (hu : p < 2*q) (hr : r < q) :
    p + arcJump p q r = r+q*arcDeg p q r ∧ arcJump p q r < q ∧
    arcFac p q r = 2^arcDeg p q r := by
  unfold arcJump arcDeg arcFac
  split_ifs <;> norm_num <;> omega

theorem arc_carry {x p q k : ℕ} {H : ℕ → ℕ} (d : ArcLevelsData x p q k H)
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
