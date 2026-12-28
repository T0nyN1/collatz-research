import Coverage.NegFivePair
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem gate_lift_of (D : type_of% @neg_five_run)
    {z u m : ℕ} (h : z+5=8^(m+1)*u) (hc : u%8=5) :
    ∃ v, 9^m*u=8*v+5 ∧ F (3*m+6) z=9*v+5 := by
  have he (m : ℕ) : 9^m*u%8=5 := by
    induction m with
    | zero => simpa using hc
    | succ m ih => rw [pow_succ',mul_assoc];omega
  let v := 9^m*u/8
  have hv : 9^m*u=8*v+5 := by have := he m;unfold v;omega
  refine ⟨v,hv,?_⟩
  have hk := D h
  rw [pow_succ',mul_assoc,hv] at hk
  rw [show 3*m+6=3*(m+1)+3 by omega,addF]
  generalize F (3*(m+1)) z = y at hk ⊢
  change T (T (T y))=9*v+5
  unfold T
  split_ifs <;> omega

theorem gate_lift {z u m : ℕ} (h : z+5=8^(m+1)*u) (hc : u%8=5) :
    ∃ v, 9^m*u=8*v+5 ∧ F (3*m+6) z=9*v+5 :=
  gate_lift_of neg_five_run h hc
end
end Coverage.Direct
