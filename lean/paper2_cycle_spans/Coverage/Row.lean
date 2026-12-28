import Coverage.Stay
namespace Coverage
open Collatz InverseBudget Finset

/-- Telescope 72/(m*x) along each positive arithmetic progression. -/
theorem spaced {m l : ℕ} (hm : 0 < m) (hl : m ≤ l) {A : Finset ℕ}
    (ha : ∀ x ∈ A, l ≤ x) (hd : ∀ x ∈ A, ∀ y ∈ A, x < y → x+m ≤ y) :
    ∑ x ∈ A, 36/((x:ℚ)+2)^2 ≤ 72/((m:ℚ)*l) := by
  induction A using Finset.strongInductionOn generalizing l with
  | _ A ih =>
    by_cases hn : A.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]; positivity
    let x := A.min' hn
    have hx : x ∈ A := min'_mem A hn
    have hx0 := ha x hx
    have hmx := hl.trans hx0
    have hpos := hm.trans_le hmx
    have hb : ∀ y ∈ A.erase x, x+m ≤ y := by
      intro y hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      exact hd x hx y hy (lt_of_le_of_ne (min'_le _ y hy) (Ne.symm hne))
    have hh := ih (A.erase x) (erase_ssubset hx) (l:=x+m) (by omega) hb
      (fun u hu v hv => hd u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
    rw [← add_sum_erase A _ hx]
    calc
      _ ≤ 36/((x:ℚ)+2)^2 + 72/((m:ℚ)*(↑(x+m):ℚ)) := add_le_add_right hh _
      _ ≤ 72/((m:ℚ)*x) := by
        have hq : (m:ℚ) ≤ x := by exact_mod_cast hmx
        push_cast
        field_simp
        have h1 : (x:ℚ)*(x+m) ≤ 2*(x+2)^2 := by
          nlinarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℚ) x)]
        linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℚ) m)]
      _ ≤ _ := by
        have hl0 := hm.trans_le hl
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx0) (by positivity)

theorem row {s a : ℕ} {A : Finset ℕ}
    (ha : ∀ x ∈ A, Through (2^s) s x)
    (hc : ∀ x ∈ A, x%2^s = a) :
    (((2:ℚ)^s)^2 * ↑(3*2^s-s:ℕ)) * (∑ x ∈ A, 36/((x:ℚ)+2)^2) ≤ 216 * low s a := by
  by_cases hn : A.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,mul_zero]; positivity
  let m := 2^s
  let x := A.min' hn
  have hx : x ∈ A := min'_mem A hn
  have hm : 0 < m := by unfold m; positivity
  have hmx : m ≤ x := ha x hx 0 (Nat.zero_le s)
  have hd : ∀ u ∈ A, ∀ v ∈ A, u < v → u+m ≤ v := by
    intro u hu v hv huv
    have he : u ≡ v [MOD m] := (hc u hu).trans (hc v hv).symm
    have hh := Nat.le_of_dvd (by omega : 0 < v-u) ((Nat.modEq_iff_dvd' huv.le).mp he)
    omega
  have hh := spaced hm hmx (A:=A) (fun u hu => min'_le _ u hu) hd
  have h1 := stay_low (ha x hx)
  rw [hc x hx] at h1
  have hq : (↑(3*2^s-s:ℕ):ℚ)*(m:ℚ) ≤ 3*(low s a:ℚ)*x := by exact_mod_cast h1
  have hp : 0 < x := hm.trans_le hmx
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [show (2:ℚ)^s=(m:ℚ) by simp [m],← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℚ) m)]

def tags (s : ℕ) : Finset ℕ := (range (2^s)).filter (fun a => a%2=1)
def totalLow (s : ℕ) : ℕ := ∑ a ∈ tags s, low s a
def pen (s : ℕ) : ℕ := (2^s)^2 * (3*2^s-s)

theorem rows_of (R : type_of% @row) :
    ∀ {s : ℕ} {A : Finset ℕ}, 0 < s → (∀ x ∈ A, Through (2^s) s x ∧ x%2=1) →
      (pen s:ℚ) * (∑ x ∈ A, 36/((x:ℚ)+2)^2) ≤ 216 * totalLow s := by
  intro s A hs ha
  let f := fun x : ℕ => x%2^s
  have hf : ∀ x ∈ A, f x ∈ tags s := by
    intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    unfold f
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hs.ne')]
    exact (ha x hx).2
  rw [← sum_fiberwise_of_maps_to hf (fun x => 36/((x:ℚ)+2)^2),mul_sum,totalLow,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro a _
  have hA : ∀ x ∈ A.filter (fun x => f x = a), Through (2^s) s x :=
    fun x hx => (ha x (mem_filter.mp hx).1).1
  have hc : ∀ x ∈ A.filter (fun x => f x = a), x%2^s = a := fun _ hx => (mem_filter.mp hx).2
  unfold pen
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact R hA hc

theorem rows {s : ℕ} {A : Finset ℕ} (hs : 0 < s)
    (ha : ∀ x ∈ A, Through (2^s) s x ∧ x%2=1) :
    (pen s:ℚ) * (∑ x ∈ A, 36/((x:ℚ)+2)^2) ≤ 216 * totalLow s :=
  rows_of row hs ha

end Coverage
