import Coverage.FourTail
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem four_prefix_of (A : type_of% @four_tail)
    {n a U : ℕ} (h : 16*F (n+4) a=3^odds (n+4) a*U+23) :
    2^n*U≤a ∧ 3^odds (n+4) a*(a-2^n*U)≤2^n*23 ∧
      (a=2^n*U → odds (n+4) a=3) := by
  induction n generalizing a U with
  | zero => simpa using A h
  | succ n ih =>
    rw [show n+1+4=1+(n+4) by omega,addF 1] at h
    have hj : odds (1+(n+4)) a=a%2+odds (n+4) (T a) := by
      rw [Nat.add_comm,odds_first,add_comm]
    rw [hj,pow_add,mul_comm (3^(a%2)),mul_assoc] at h
    change 16*F (n+4) (T a)=_ at h
    obtain ⟨hl,hb,he⟩ := ih h
    rw [show n+1+4=1+(n+4) by omega,hj,pow_succ',mul_assoc 2 (2^n) U,
      mul_assoc 2 (2^n) 23]
    rw [mul_left_comm (2^n) (3^(a%2))] at hl hb he
    rcases Nat.mod_two_eq_zero_or_one a with hp|hp
    · simp only [hp,pow_zero,one_mul,zero_add] at hl hb he ⊢
      have hv : a=2*T a := by rw [T,ite_eq_left hp];omega
      have ht : a-2*(2^n*U)=2*(T a-2^n*U) := by omega
      rw [ht,mul_left_comm (3^odds (n+4) (T a)) 2]
      exact ⟨by omega,Nat.mul_le_mul_left 2 hb,fun hh => he (by omega)⟩
    · simp only [hp,pow_one,pow_add] at hl hb he ⊢
      have hv : 3*a+1=2*T a := by rw [T,ite_eq_right (by omega)];omega
      have ht : 3*(a-2*(2^n*U)) ≤ 2*(T a-3*(2^n*U)) := by omega
      rw [mul_comm 3 (3^odds (n+4) (T a)),mul_assoc]
      refine ⟨by omega,(Nat.mul_le_mul_left _ ht).trans ?_,by omega⟩
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hb

theorem four_prefix {n a U : ℕ} (h : 16*F (n+4) a=3^odds (n+4) a*U+23) :
    2^n*U≤a ∧ 3^odds (n+4) a*(a-2^n*U)≤2^n*23 ∧
      (a=2^n*U → odds (n+4) a=3) :=
  four_prefix_of four_tail h
end
end Coverage.Direct
