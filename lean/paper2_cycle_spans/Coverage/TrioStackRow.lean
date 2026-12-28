import Coverage.TrioRollTower
import Coverage.Shift

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- One actual residue and its short-clock identity. -/
def StackRow (j s p b z : ℕ) : Prop :=
  b<2^(2*s+1) ∧ 4*(2^(2*s+1)*z)+1=9^j*(4*b+1) ∧
  F (2*s+1) b=3^p*z+1 ∧ odds (2*s+1) b=2*j+p

instance (j s p b z : ℕ) : Decidable (StackRow j s p b z) := by
  unfold StackRow
  infer_instance

theorem stack_cancel {n j v z b c : ℕ} (hb : b<2^n)
    (hv : 4*(2^n*z)+1=9^j*(4*v+1)) (hc : 4*(2^n*c)+1=9^j*(4*b+1)) :
    ∃ u, v=b+2^n*u ∧ z=c+9^j*u := by
  have he : 9^j*v+2^n*c=9^j*b+2^n*z := by
    rw [mul_add (9^j),mul_one,mul_left_comm (9^j) 4] at hv hc
    omega
  have hr : v%2^n=b%2^n := by
    change v ≡ b [MOD 2^n]
    apply Nat.ModEq.cancel_left_of_coprime (c:=9^j)
      ((by decide : Nat.Coprime 2 9).pow n j)
    have hm := congrArg (fun x => x%2^n) he
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using hm
  let u := v/2^n
  have ht : v=b+2^n*u := by
    unfold u
    rw [Nat.mod_eq_of_lt hb] at hr
    exact (show v%2^n+2^n*(v/2^n)=v from Nat.mod_add_div _ _).symm.trans
      (by rw [hr])
  refine ⟨u,ht,?_⟩
  rw [ht,mul_add,mul_left_comm (9^j) (2^n)] at he
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^n by positivity)
  rw [mul_add]
  omega

theorem StackRow.lift {j s p b c : ℕ} (h : StackRow j s p b c)
    {v z : ℕ} (hv : 4*(2^(2*s+1)*z)+1=9^j*(4*v+1)) :
    F (2*s+1) v=3^p*z+1 := by
  obtain ⟨hb,hc,ht,ho⟩ := h
  obtain ⟨u,hu,hz⟩ := stack_cancel hb hv hc
  have hg := (Coverage.shift (2*s+1) b u).2.2
  change F (2*s+1) _=F (2*s+1) b+_ at hg
  rw [hu,hg,ht,ho,hz,pow_add,pow_mul,show (3:ℕ)^2=9 by decide]
  ring

theorem stack_binary (s : ℕ) : 2^(2*s+1)=2*4^s := by
  rw [pow_succ',pow_mul]
  rfl

end
end Coverage.GcdAttack.Trio

