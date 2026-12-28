import Coverage.ShadeNear
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

def Scalable (H : ℕ → ℝ) :=
  (∀ n, 0≤H n) ∧ Monotone H ∧
  (∀ n, H (2*n)=2*H n) ∧ (∀ n, H (3*n)=3*H n)

def Stretch (H : ℕ → ℝ) (a : ℕ) := ∀ n, H (a*n)=a*H n

theorem Stretch.pow {H : ℕ → ℝ} {a : ℕ} (h : Stretch H a) (j : ℕ) :
    Stretch H (a^j) := by
  intro n
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',mul_assoc,h,ih,Nat.cast_mul,mul_assoc]

theorem smooth_stretch {H : ℕ → ℝ} (h : Scalable H) {a : ℕ} (ha : Smooth a) :
    Stretch H a := by
  have h2 : Stretch H 2 := by intro n;simpa using h.2.2.1 n
  have h3 : Stretch H 3 := by intro n;simpa using h.2.2.2 n
  obtain ⟨i,j,rfl⟩ := ha
  intro n
  rw [mul_assoc,h3.pow i,h2.pow j,Nat.cast_mul,mul_assoc]

theorem shade_fence {H : ℕ → ℝ} (h : Scalable H) {a b : ℕ}
    (ha : Smooth a) (hb : Smooth b) (hq : 1<(a:ℝ)/b) {n : ℕ} (hn : 1≤n) :
    H n≤((a:ℝ)/b)*(n*H 1) ∧ n*H 1≤((a:ℝ)/b)*H n := by
  let q := (a:ℝ)/b
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near (show (1:ℝ)≤n by exact_mod_cast hn) hq
  have hp : 0<(b:ℝ) := by exact_mod_cast smooth_pos hb
  have hc : q^j*H 1≤H n := by
    rw [div_pow,div_le_iff₀ (by positivity)] at hl
    have he : a^j≤b^j*n := by rw [mul_comm] at hl;exact_mod_cast hl
    have ht := h.2.1 he
    rw [show a^j=a^j*1 by simp] at ht
    rw [(smooth_stretch h ha).pow j,(smooth_stretch h hb).pow j] at ht
    push_cast at ht
    unfold q
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have hd : H n≤q^(j+1)*H 1 := by
    rw [div_pow,lt_div_iff₀ (by positivity)] at hu
    have he : b^(j+1)*n≤a^(j+1) := by rw [mul_comm] at hu;exact_mod_cast hu.le
    have ht := h.2.1 he
    rw [show a^(j+1)=a^(j+1)*1 by simp] at ht
    rw [(smooth_stretch h hb).pow (j+1),(smooth_stretch h ha).pow (j+1)] at ht
    push_cast at ht
    unfold q
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  constructor
  · rw [pow_succ',mul_assoc] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (h.1 _))
      (zero_le_one.trans hq.le))
  · apply (mul_le_mul_of_nonneg_right hu.le (h.1 _)).trans
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (zero_le_one.trans hq.le)

end
end Coverage.Shade
