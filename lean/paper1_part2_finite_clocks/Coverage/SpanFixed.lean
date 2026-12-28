import Coverage.SpanRoot
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable {A : ℕ} {c : ℕ → ℕ}

def spanBase (A : ℕ) := 200*(max 1 A)^2
def spanFixed (A k : ℕ) := k+A*k.sqrt

theorem span_min (A : ℕ) : 200≤spanBase A := by
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem span_floor (hr : 200≤r) : 192*(r+1)^2≤200*r^2 := by
  have h := Nat.pow_le_pow_left (by omega : 100*(r+1)≤101*r) 2
  linarith only [h,Nat.zero_le (r^2)]

theorem span_fixed_of (S : type_of% @span_root) :
    ∀ {k A : ℕ}, 192*(spanBase A)^3≤k →
    let m := spanBase A
    let r := spanSize k m
    0<r ∧ m≤r ∧ 192*m*r^2≤k ∧ spanFixed A k≤k+m*r := by
  intro k A hk
  let m := spanBase A
  let r := spanSize k m
  have h0 : 200≤m := span_min _
  obtain ⟨h1,h2,h3⟩ := S (m:=m) (by omega) k
  have hm : m≤r := h3 m (by change 192*m^3≤k at hk;convert hk using 1;ring)
  have ha : 200*A^2≤m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)
  have hb : k≤200*m*r^2 := by
    apply h2.le.trans
    have hz := Nat.mul_le_mul_left m (span_floor (h0.trans hm))
    change 192*m*(r+1)^2≤200*m*r^2
    linarith only [hz]
  refine ⟨by change 0<r;omega,hm,h1,Nat.add_le_add_left ?_ k⟩
  change A*k.sqrt ≤ m*r
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [mul_pow,mul_pow m]
  have hs : k.sqrt^2≤k := by rw [pow_two];exact Nat.sqrt_le _
  apply (Nat.mul_le_mul_left (A^2) (hs.trans hb)).trans
  convert Nat.mul_le_mul_right (m*r^2) ha using 1 <;> ring

theorem span_fixed (hk : 192*(spanBase A)^3≤k) :
    let m := spanBase A
    let r := spanSize k m
    0<r ∧ m≤r ∧ 192*m*r^2≤k ∧ spanFixed A k≤k+m*r :=
  span_fixed_of span_root hk

end
end Coverage.Shade
