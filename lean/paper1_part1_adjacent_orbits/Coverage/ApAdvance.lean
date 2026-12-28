import Coverage.ApWord
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

def along (r k x : ℕ) := (guide r)^[k] x

theorem along_zero (r x : ℕ) : along r 0 x=x := rfl
theorem along_succ (r k x : ℕ) : along r (k+1) x=guide r (along r k x) :=
  Function.iterate_succ_apply' _ _ _

theorem along_unit (r x : ℕ) (hk : 0<k) : ¬3∣along r k x := by
  cases k with
  | zero => omega
  | succ k => rw [along_succ];apply guide_unit

theorem ap_advance_of (W : type_of% @ap_word) :
    ∀ {f : ℕ → ℝ} {d x : ℕ}, Preserved f → Odd d → ApGood f d x →
    ∀ r k, ApGood f (3^((r+1)*k)*d) (along r k x) := by
  intro f d x hf hd h r k
  induction k with
  | zero => simpa only [along_zero,mul_zero,pow_zero,one_mul] using h
  | succ k ih =>
    rw [along_succ,mul_add,mul_one,pow_add,mul_comm (3^((r+1)*k)),mul_assoc]
    exact W hf ((show Odd (3:ℕ) by decide).pow.mul hd) ih r

theorem ap_advance (hf : Preserved f) (hd : Odd d) (h : ApGood f d x) (r k : ℕ) :
    ApGood f (3^((r+1)*k)*d) (along r k x) :=
  ap_advance_of ap_word hf hd h r k

end
end Coverage.Shade
