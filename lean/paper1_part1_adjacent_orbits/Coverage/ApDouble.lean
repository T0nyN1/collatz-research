import Coverage.ApHalf
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_double_of (H : type_of% @ap_half) (M : type_of% @ap_move) :
    ∀ {f : ℕ → ℝ} {d x : ℕ}, Preserved f → Odd d → ApGood f d x →
      ∀ k : ℕ, ApGood f d (2^k*x) := by
  intro f d x hf ho h k
  have more (y j : ℕ) (hy : ApGood f d (2^j*y)) : ApGood f d y := by
    induction j with
    | zero => simpa using hy
    | succ i ih =>
      rw [pow_succ',mul_assoc] at hy
      exact ih (H hf hy (Nat.ModEq.refl _))
  have hd : 0<d := by rw [Nat.odd_iff] at ho;omega
  have hphi := Nat.totient_pos.mpr hd
  have hc := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    apply more _ (d.totient-1)
    apply M ih
    rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel hphi]
    simpa using hc.symm.mul_right (2^k*x)

theorem ap_double (hf : Preserved f) (ho : Odd d) (h : ApGood f d x) (k : ℕ) :
    ApGood f d (2^k*x) :=
  ap_double_of ap_half ap_move hf ho h k

end
end Coverage.Shade
