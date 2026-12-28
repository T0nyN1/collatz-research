import Coverage.ApBranches
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

def guide : ℕ → ℕ → ℕ
  | 0,x => 3*x+2
  | r+1,x => guide r (3*x+1)

theorem ap_word_of (B : type_of% @ap_branches) :
    ∀ {f : ℕ → ℝ} {d x : ℕ}, Preserved f → Odd d → ApGood f d x →
    ∀ r, ApGood f (3^(r+1)*d) (guide r x) := by
  intro f d x hf hd h r
  induction r generalizing d x with
  | zero => simpa only [guide,zero_add,pow_one] using (B hf hd h).2
  | succ r ih =>
    rw [guide,pow_succ _ (r+1),mul_assoc]
    exact ih ((show Odd (3:ℕ) by decide).mul hd) (B hf hd h).1

theorem ap_word (hf : Preserved f) (hd : Odd d) (h : ApGood f d x) (r : ℕ) :
    ApGood f (3^(r+1)*d) (guide r x) := ap_word_of ap_branches hf hd h r

theorem guide_double (r x : ℕ) : 2*guide r x=3^(r+1)*(2*x+1)+1 := by
  induction r generalizing x with
  | zero => simp [guide];ring
  | succ r ih =>
    rw [guide,ih,pow_succ _ (r+1)]
    ring

theorem guide_unit (r x : ℕ) : ¬3∣guide r x := by
  induction r generalizing x with
  | zero => rw [guide];omega
  | succ r ih => exact ih _

end
end Coverage.Shade
