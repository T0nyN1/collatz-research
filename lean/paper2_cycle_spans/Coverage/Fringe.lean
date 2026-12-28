import Coverage.Shell
import Coverage.Transfer
namespace Coverage.Pay
open Collatz InverseBarrier Finset

theorem unit_next {x : ℕ} (h : x%3≠0) : T x % 3 ≠ 0 := by
  rw [T]; split <;> omega

theorem odd_next {x : ℕ} (h : x%2=1) : T x % 3 ≠ 0 := by
  rw [T];split <;>omega

theorem odd_then_unit {i j x : ℕ} (hi : i < j) (h : orbit T i x % 2 = 1) :
    orbit T j x % 3 ≠ 0 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  rw [orbit_join,orbit_succ']
  clear hi
  induction p with
  | zero => exact odd_next h
  | succ p ih => rw [orbit_succ'];exact unit_next ih

noncomputable section
def extra (y : ℕ) : ℝ := if y%2=1 ∧ y%3=0 then 7/M else 0

theorem extra_nn (y : ℕ) : 0 ≤ extra y := by unfold extra;split <;> positivity

theorem extra_bound (t x : ℕ) :
    ∑ i ∈ range t, extra (orbit T i x) ≤ 7/M := by
  let p := fun i => orbit T i x % 2=1 ∧ orbit T i x % 3=0
  let S := (range t).filter p
  have h : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ai,bi⟩ := (mem_filter.mp hi).2
    obtain ⟨aj,bj⟩ := (mem_filter.mp hj).2
    rcases lt_trichotomy i j with h|h|h
    · exact (odd_then_unit h ai bj).elim
    · exact h
    exact (odd_then_unit h aj bi).elim
  unfold extra
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast h)

def fringe (k : ℕ) : ℝ := 7/(3*2^max k 16)
def reserve (k : ℕ) : ℝ := (↑(16-k:ℕ):ℝ)*(7/M)+2*fringe k

theorem fringe_pos (k : ℕ) : 0 ≤ fringe k := by unfold fringe;positivity

theorem reserve_diff (k : ℕ) : reserve k - reserve (k+1) = fringe k := by
  unfold reserve fringe
  by_cases hk : k < 16
  · rw [max_eq_right hk.le,max_eq_right (by omega : k+1 ≤ 16),
      show 16-k=16-(k+1)+1 by omega,Nat.cast_add]
    norm_num [M];ring
  rw [max_eq_left (by omega : 16 ≤ k),max_eq_left (by omega : 16 ≤ k+1),
    Nat.sub_eq_zero_of_le (by omega),Nat.sub_eq_zero_of_le (by omega : 16 ≤ k+1),pow_succ]
  push_cast;ring

theorem fringe_bound (t : ℕ) :
    ∑ i ∈ range t, fringe (t-i-1) ≤ 18*(7/M) := by
  let f := fun i => reserve (t-i)
  have he (i : ℕ) (hi : i ∈ range t) : fringe (t-i-1) = f (i+1)-f i := by
    have h := mem_range.mp hi
    rw [←reserve_diff,show t-i-1+1=t-i by omega,Nat.sub_sub]
  rw [sum_congr rfl he,sum_range_sub]
  have h0 : f t = 18*(7/M) := by norm_num [f,reserve,fringe,M]
  rw [h0]
  exact sub_le_self _ (by unfold f reserve fringe;positivity)

theorem even_dormant {x t : ℕ} (hx : M ≤ x) (ht : 1 < t) (he : x%2=0) :
    due t x ≤ 0 := by
  have hp : 0 < x := pos_M.trans_le hx
  have h1 : 0 < T x := by have := m_big.trans hx; unfold T; split <;>omega
  have hl : 6/(x:ℝ) ≤ capital (t-1) (T x) := by
    have hu : (T x:ℝ) ≤ x := by exact_mod_cast (show T x ≤ x by unfold T;split_ifs;omega)
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hu).trans
      ((div_le_iff₀' (by positivity)).mpr (floor_cap (by omega) h1))
  by_contra! h
  rw [due,active (by omega) h,rate,ite_eq_left he,zero_add] at h
  linarith

end
end Coverage.Pay
