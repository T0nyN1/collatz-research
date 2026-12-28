import Coverage.Fringe
import Coverage.Price16
namespace Coverage.Pay
open Collatz Finset

theorem locate {x : ℕ} (h : M ≤ x) :
    ∃ s : ℕ, 16 ≤ s ∧ s < x ∧ 3*2^s ≤ x ∧ x < 6*2^s := by
  let s := Nat.log 2 (x/3)
  have ho : 2^16 ≤ x/3 := by unfold M at h;omega
  have hs : 16 ≤ s := Nat.le_log_of_pow_le (by decide) ho
  have hl : 2^s ≤ x/3 := Nat.pow_log_le_self _ (by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (x/3)
  change x/3 < 2^(s+1) at hu
  rw [pow_succ] at hu
  have := Nat.lt_two_pow_self (n:=s)
  exact ⟨s,hs,by omega,by omega,by omega⟩

noncomputable section
def alloc (s x : ℕ) : ℝ := if x ∈ shell s then bill s x else 0
def box (l x : ℕ) := ∑ i ∈ range l, alloc (16+i) x

theorem alloc_nn (s x : ℕ) : 0 ≤ alloc s x := by
  unfold alloc;split
  · exact bill_nn _ _
  exact le_rfl

theorem box_nn (l x : ℕ) : 0 ≤ box l x :=
  sum_nonneg (fun _ _ => alloc_nn _ _)

/-- A bound independent of the finite set of inputs. -/
theorem box_bound (P : type_of% @price16) (l : ℕ) (S : Finset ℕ) :
    ∑ x ∈ S, box l x ≤ (7/12)*(14196183627/4294967296) := by
  unfold box
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (P l) (by norm_num : (0:ℝ) ≤ 7/12))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  unfold alloc
  rw [←sum_filter]
  refine le_trans ?_ (shell_bound _)
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => bill_nn _ _)

theorem short_pay {x t s : ℕ} (ht : 0 < t) (hs : 16 ≤ s) (hc : t ≤ s)
    (hx : 3*2^s ≤ x) : due t x ≤ fringe (t-1) := by
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  refine (due_bound ht hp).trans ?_
  have hg : (3:ℝ)*2^s ≤ x := by exact_mod_cast hx
  have h2 : (2:ℝ)^max (t-1) 16 ≤ 2^s := pow_le_pow_right₀ (by norm_num) (by omega)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

theorem pay_at (T0 : type_of% @transfer) {l x t : ℕ} (hh : High t x)
    (ht : 0 < t) (hl : x < l) :
    due t x ≤ box l x + fringe (t-1) + extra x := by
  have hx : M ≤ x := hh 0 ht
  have hp : 0 < x := pos_M.trans_le hx
  have he := extra_nn x
  have hf := fringe_pos (t-1)
  have hb := box_nn l x
  obtain ⟨s,hs,h1,h2,h3⟩ := locate hx
  by_cases hc : t ≤ s
  · linarith only [he,hb,short_pay ht hs hc h2]
  by_cases hu : x%3=0
  · by_cases hv : x%2=1
    · have h4 := (due_bound ht hp).trans (div_le_div_of_nonneg_left (by norm_num)
        (by exact_mod_cast pos_M : (0:ℝ) < M) (by exact_mod_cast hx))
      rw [extra,ite_eq_left ⟨hv,hu⟩]
      linarith only [hb,hf,h4]
    linarith only [hb,hf,he,even_dormant hx (by omega : 1<t) (by omega)]
  have h4 : x ∈ shell s := in_shell.mpr ⟨h2,h3,hu⟩
  have hb' : bill s x ≤ box l x := by
    have ha := single_le_sum (s:=range l) (f:=fun i => alloc (16+i) x)
      (fun i _ => alloc_nn _ _) (mem_range.mpr (by omega : s-16<l))
    rw [Nat.add_sub_of_le hs,alloc,ite_eq_left h4] at ha
    exact ha
  have h5 : due t x ≤ bill s x := (le_div_iff₀' (by positivity : (0:ℝ)<x)).mpr
    (T0 hh (lt_of_not_ge hc))
  linarith only [he,hf,hb',h5]
end
end Coverage.Pay
