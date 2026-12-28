import Coverage.Edges
namespace Coverage.Pay
open Collatz Finset

def HighAt (n t x : ℕ) := ∀ i < t, 3*2^n ≤ orbit T i x
theorem HighAt.high {n t x : ℕ} (h : HighAt n t x) (hn : 16 ≤ n) : High t x := by
  intro i hi
  exact le_trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 2) hn)) (h i hi)

noncomputable section
def chest (n l x : ℕ) := ∑ i ∈ range l, alloc (n+i) x

theorem chest_nn (n l x : ℕ) : 0 ≤ chest n l x :=
  sum_nonneg (fun _ _ => alloc_nn _ _)

theorem chest_bound (A : type_of% @sqrt_life) (n l : ℕ) (S : Finset ℕ) :
    ∑ x ∈ S, chest n l x ≤ (7/12)*(213*rho^n) := by
  unfold chest
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (price_range A n l) (by norm_num : (0:ℝ) ≤ 7/12))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  unfold alloc
  rw [←sum_filter]
  refine le_trans ?_ (shell_bound _)
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => bill_nn _ _)

theorem pay_high (T0 : type_of% @transfer) {n l x t : ℕ} (hn : 16 ≤ n)
    (hh : HighAt n t x) (ht : 0 < t) (hl : x < l) :
    due t x ≤ chest n l x + edge n (t-1) + lonely n x := by
  have hx : M ≤ x := hh.high hn 0 ht
  have hn0 : 3*2^n ≤ x := hh 0 ht
  have hp : 0 < x := pos_M.trans_le hx
  have he := lonely_nn n x
  have hf := coin_nn (max n (t-1))
  change 0 ≤ edge n (t-1) at hf
  have hb := chest_nn n l x
  obtain ⟨s,hs,h1,h2,h3⟩ := locate hx
  have hn' : n ≤ s := by
    by_contra! h
    have h4 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h)
    rw [pow_succ] at h4
    omega
  have hd {b : ℕ} (h : b ≤ s) : due t x ≤ coin b := by
    refine (due_bound ht hp).trans ?_
    have hg : (3:ℝ)*2^s ≤ x := by exact_mod_cast h2
    have h4 : (2:ℝ)^b ≤ 2^s := pow_le_pow_right₀ (by norm_num) h
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  by_cases hc : t ≤ s
  · have h4 : due t x ≤ edge n (t-1) := hd (by omega)
    linarith only [he,hb,h4]
  by_cases hu : x%3=0
  · by_cases hv : x%2=1
    · have h4 : lonely n x = coin n := by
        rw [lonely,extra,ite_eq_left ⟨hv,hu⟩];norm_num [M];ring
      linarith only [hb,hf,h4,hd hn']
    linarith only [hb,hf,he,even_dormant hx (by omega : 1<t) (by omega)]
  have h4 : x ∈ shell s := in_shell.mpr ⟨h2,h3,hu⟩
  have hb' : bill s x ≤ chest n l x := by
    have ha := single_le_sum (s:=range l) (f:=fun i => alloc (n+i) x)
      (fun i _ => alloc_nn _ _) (mem_range.mpr (by omega : s-n<l))
    rw [Nat.add_sub_of_le hn',alloc,ite_eq_left h4] at ha
    exact ha
  have h5 : due t x ≤ bill s x := (le_div_iff₀' (by positivity : (0:ℝ)<x)).mpr
    (T0 (hh.high hn) (lt_of_not_ge hc))
  linarith only [he,hf,hb',h5]

end
end Coverage.Pay
