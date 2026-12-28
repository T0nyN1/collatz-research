import Coverage.ShadeMeetRoot
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

open scoped Classical
variable {P : ℕ → Prop}

def hits (P : ℕ → Prop) (k : ℕ) := ((range (2^k)).filter P).card
def radixH : ℝ := (2:ℝ)^high
def dyadic (P : ℕ → Prop) (k : ℕ) := (hits P k:ℝ)/radixH^k

theorem radix_pos : 0<radixH := by unfold radixH;positivity
theorem dyadic_nn (P : ℕ → Prop) (k : ℕ) : 0≤dyadic P k :=
  div_nonneg (Nat.cast_nonneg _) (pow_pos radix_pos k).le

theorem flag_nn (P : ℕ → Prop) (n : ℕ) : 0≤flag P n := by
  unfold flag
  split <;> norm_num

theorem hits_eq (P : ℕ → Prop) (k : ℕ) :
    (hits P k:ℝ)=runSum (flag P) (2^k) := by
  unfold hits flag runSum
  rw [sum_boole]

theorem two_next (k : ℕ) : 2^(k+1)=2^k+2^k := by rw [pow_succ];omega

theorem shade_ring (P : ℕ → Prop) (k : ℕ) :
    (∑ i ∈ range (2^k),charge high (flag P) (2^k+i)) ≤
      dyadic P (k+1)*radixH := by
  unfold dyadic
  rw [pow_succ,hits_eq,two_next,div_mul_eq_div_div,div_mul_cancel₀ _ radix_pos.ne']
  unfold runSum
  rw [sum_range_add,add_div,sum_div,sum_div]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg (fun i _ => div_nonneg (flag_nn _ _) (pow_pos radix_pos _).le)
  apply sum_le_sum
  intro i _
  unfold charge
  rw [abs_of_nonneg (flag_nn _ _)]
  apply div_le_div_of_nonneg_left (flag_nn _ _) (pow_pos radix_pos _)
  unfold radixH toll
  rw [←Real.rpow_mul_natCast (by norm_num),mul_comm high,
    Real.rpow_natCast_mul (by norm_num)]
  push_cast
  exact Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) i]) high_pos.le

end
end Coverage.Shade
