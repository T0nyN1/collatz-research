import Coverage.BorderLeast
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem contact_scale (v i : ℕ) :
    v≤2^i*F i v ∧ (F i v%3=0 → v=2^i*F i v ∧ v%3=0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,mul_assoc,addF i 1]
    change v≤2^i*(2*T (F i v)) ∧
      (T (F i v)%3=0 → v=2^i*(2*T (F i v)) ∧ v%3=0)
    constructor
    · exact ih.1.trans (Nat.mul_le_mul_left _ (by unfold T;split <;> omega))
    intro h
    have he : 2*T (F i v)=F i v ∧ F i v%3=0 := by
      unfold T at h ⊢
      split_ifs at * <;> omega
    rw [he.1];exact ih.2 he.2

end
end Coverage.Direct
