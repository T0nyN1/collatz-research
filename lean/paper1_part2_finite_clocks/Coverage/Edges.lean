import Coverage.PriceDecay
import Coverage.ShellBill
namespace Coverage.Pay
open Finset Collatz
noncomputable section

def coin (n : ℕ) : ℝ := 7/(3*2^n)
def edge (n k : ℕ) := coin (max n k)
def leftOver (n k : ℕ) : ℝ := (↑(n-k:ℕ):ℝ)*coin n + 2*edge n k

theorem coin_nn (n : ℕ) : 0 ≤ coin n := by unfold coin;positivity

theorem edge_diff (n k : ℕ) : leftOver n k-leftOver n (k+1)=edge n k := by
  unfold leftOver edge
  by_cases h : k<n
  · rw [max_eq_left h.le,max_eq_left (by omega : k+1≤n),
      show n-k=n-(k+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  rw [max_eq_right (by omega : n≤k),max_eq_right (by omega : n≤k+1),
    Nat.sub_eq_zero_of_le (by omega),Nat.sub_eq_zero_of_le (by omega : n≤k+1)]
  unfold coin;rw [pow_succ];push_cast;ring

theorem edge_bound (n t : ℕ) :
    ∑ i ∈ range t, edge n (t-i-1) ≤ (n+2:ℝ)*coin n := by
  let F := fun i => leftOver n (t-i)
  have he (i : ℕ) (hi : i ∈ range t) : edge n (t-i-1) = F (i+1)-F i := by
    have h := mem_range.mp hi
    rw [←edge_diff,show t-i-1+1=t-i by omega,Nat.sub_sub]
  rw [sum_congr rfl he,sum_range_sub]
  have h0 : F t = (n+2:ℝ)*coin n := by simp [F,leftOver,edge,add_mul]
  rw [h0]
  exact sub_le_self _ (by unfold F leftOver edge coin;positivity)

def lonely (n x : ℕ) := coin n * (M:ℝ) / 7 * extra x

theorem lonely_nn (n x : ℕ) : 0 ≤ lonely n x :=
  mul_nonneg (by unfold coin;positivity) (extra_nn _)

theorem lonely_bound (n t x : ℕ) :
    ∑ i ∈ range t, lonely n (orbit T i x) ≤ coin n := by
  unfold lonely
  rw [←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (extra_bound t x)
    (by unfold coin; positivity : (0:ℝ) ≤ coin n * M/7))
  norm_num [M]
  linarith

theorem edge_small {n : ℕ} (hn : 16 ≤ n) :
    (n+3:ℝ)*coin n ≤ rho^n := by
  have h : 7*(n+3:ℝ) ≤ 3*(2*rho)^n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [rho]
    | succ n hn ih =>
      rw [pow_succ,Nat.cast_succ]
      have hl : (16:ℝ) ≤ n := by exact_mod_cast hn
      unfold rho at *
      linarith
  rw [mul_pow] at h
  unfold coin
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [h]

end
end Coverage.Pay
