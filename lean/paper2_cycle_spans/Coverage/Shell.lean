import Coverage.ReadSum
namespace Coverage.Pay
open Finset Nat

def shell (s : ℕ) : Finset ℕ := (Ico (3*2^s) (6*2^s)).filter (fun x => x%3≠0)

theorem in_shell {s x : ℕ} :
    x ∈ shell s ↔ 3*2^s ≤ x ∧ x < 6*2^s ∧ x%3≠0 := by
  simp [shell,and_assoc]

theorem close_mod {q x y : ℕ} (h : x ≡ y [MOD q])
    (h1 : x < y+q) (h2 : y < x+q) : x=y := by
  rcases le_total x y with hx|hy
  · have hd := (Nat.modEq_iff_dvd' hx).mp h
    by_contra! hne
    have := Nat.le_of_dvd (by omega : 0 < y-x) hd
    omega
  · have hd := (Nat.modEq_iff_dvd' hy).mp h.symm
    by_contra! hne
    have := Nat.le_of_dvd (by omega : 0 < x-y) hd
    omega

theorem shell_counts {s : ℕ} {S : Finset ℕ} (hs : S ⊆ shell s)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x%2^s=y%2^s) :
    S.card ≤ 2 ∧ (S.filter (fun x => x < 4*2^s)).card ≤ 1 := by
  have h (x) (hx : x ∈ S) := in_shell.mp (hs hx)
  constructor
  · have h1 : S.card ≤ (Ico 1 3 : Finset ℕ).card := by
      apply card_le_card_of_injOn (fun x => x%3)
      · intro x hx;rw [mem_coe,mem_Ico];change 1 ≤ x%3 ∧ x%3 < 3;have := h x hx;omega
      intro x hx y hy he
      have hm : x ≡ y [MOD 3*2^s] :=
        (Nat.modEq_and_modEq_iff_modEq_mul
          ((show Nat.Coprime 3 2 by decide).pow_right s)).mp ⟨he,hu x hx y hy⟩
      have h2 := h x hx
      have h3 := h y hy
      exact close_mod hm (by omega) (by omega)
    exact h1.trans (by decide)
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have h2 := h x hx
  have h3 := h y hy
  exact close_mod (q:=2^s) (hu x hx y hy) (by omega) (by omega)

theorem shell_weight {s : ℕ} {S : Finset ℕ} (hs : S ⊆ shell s)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x%2^s=y%2^s) :
    ∑ x ∈ S, ((2:ℝ)^s / x) ≤ 7/12 := by
  obtain ⟨h1,h2⟩ := shell_counts hs hu
  have h1' : (S.card:ℝ) ≤ 2 := by exact_mod_cast h1
  have h2' : ((S.filter (fun x => x < 4*2^s)).card:ℝ) ≤ 1 := by exact_mod_cast h2
  calc
    _ ≤ ∑ x ∈ S, ((1:ℝ)/4 + if x < 4*2^s then 1/12 else 0) := by
      apply sum_le_sum
      intro x hx
      have hl : 3*(2:ℝ)^s ≤ x := by exact_mod_cast (in_shell.mp (hs hx)).1
      have hp : (0:ℝ) < x := lt_of_lt_of_le (by positivity) hl
      rw [div_le_iff₀ hp]
      split
      · linarith
      · rename_i h
        have hh : 4*(2:ℝ)^s ≤ x := by exact_mod_cast (le_of_not_gt h)
        linarith
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      linarith only [h1',h2']

noncomputable def bill (s x : ℕ) : ℝ := fee (read s start x)/x

theorem bill_nn (s x : ℕ) : 0 ≤ bill s x := div_nonneg (fee_nn _) (by positivity)

theorem shell_bound (s : ℕ) : ∑ x ∈ shell s, bill s x ≤ 7/12 * avg fee s start := by
  let m := 2^s
  let group := fun a => (shell s).filter (fun x => x%m=a)
  have hf := sum_fiberwise_of_maps_to (s:=shell s) (t:=range m) (g:=fun x => x%m)
    (fun x _ => mem_range.mpr (Nat.mod_lt _ (by unfold m; positivity))) (bill s)
  have hp : (0:ℝ) < 2^s := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [←hf, mul_left_comm,←read_mean,mul_sum,mul_sum]
  apply sum_le_sum
  intro a _
  have hu : ∀ x ∈ group a, x%m=a := fun _ h => (mem_filter.mp h).2
  have hg : group a ⊆ shell s := filter_subset _ _
  have h := shell_weight hg (fun x hx y hy => (hu x hx).trans (hu y hy).symm)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (fee_nn (read s start a)))
  rw [mul_sum,sum_mul]
  apply le_of_eq
  refine sum_congr rfl ?_
  intro x hx
  rw [bill,read_mod s x,show x%2^s=a from hu x hx]
  ring
end Coverage.Pay
