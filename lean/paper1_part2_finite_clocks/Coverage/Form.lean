import Coverage.Denom
import Coverage.Peak
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

namespace Coverage.Sep
noncomputable section

def mon (c u v : ℕ) (x : ℝ) : ℝ := c * (-x)^u * (-12/x)^v

/-- Nonnegative integer combinations of products of the two bases. -/
inductive Form : ℕ → (ℝ → ℝ) → Prop
  | term {d : ℕ} (c u v : ℕ) (hu : u ≤ d) (hv : v ≤ d) : Form d (mon c u v)
  | plus {d : ℕ} {f g : ℝ → ℝ} (hf : Form d f) (hg : Form d g) :
      Form d (fun x => f x + g x)

theorem Form.mul {d e : ℕ} {f g : ℝ → ℝ} (h : Form d f) (k : Form e g) :
    Form (d+e) (fun x => f x * g x) := by
  induction h with
  | term c u v hu hv =>
    induction k with
    | term a i j hi hj =>
      have he : (fun x => mon c u v x * mon a i j x) = mon (c*a) (u+i) (v+j) := by
        funext x
        unfold mon;rw [Nat.cast_mul,pow_add,pow_add];ring
      rw [he]
      exact Form.term _ _ _ (by omega) (by omega)
    | plus _ _ ih ig =>
      simp only [mul_add]; exact Form.plus ih ig
  | plus _ _ ih ig =>
    simp only [add_mul]; exact Form.plus ih ig

theorem Form.pow {d : ℕ} {f : ℝ → ℝ} (h : Form d f) (n : ℕ) :
    Form (d*n) (fun x => f x ^ n) := by
  induction n with
  | zero =>
    have he : mon 1 0 0 = fun _ => (1:ℝ) := by funext; simp [mon]
    simpa only [he,pow_zero,mul_zero] using (Form.term (d:=0) 1 0 0 le_rfl le_rfl)
  | succ n ih =>
    simp only [pow_succ,Nat.mul_succ]
    exact ih.mul h

def raw (x : ℝ) : ℝ :=
  mon 1 0 5 x + mon 44 0 4 x + mon 865 0 3 x + mon 10006 0 2 x +
  mon 75428 0 1 x + mon 387208 0 0 x + mon 114248 1 0 x + mon 22960 2 0 x +
  mon 3008 3 0 x + mon 232 4 0 x + mon 8 5 0 x

theorem raw_form : Form 5 raw := by
  unfold raw
  repeat' apply Form.plus
  all_goals apply Form.term <;> decide

theorem raw_eq {x : ℝ} (hx : x ≠ 0) : raw x = P x := by
  unfold raw mon P
  push_cast;field_simp;ring

theorem raw_mass : raw (-1) = 5529600 := by
  rw [raw_eq (by norm_num)]; norm_num [P]

def Euler (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → HasDerivAt f (u*f x/x) x

theorem Euler.const (c : ℝ) : Euler (fun _ => c) 0 := by
  intro x hx
  simpa using hasDerivAt_const x c

theorem Euler.mul {f g : ℝ → ℝ} {u v : ℝ} (h : Euler f u) (k : Euler g v) :
    Euler (fun x => f x * g x) (u+v) := by
  intro x hx
  convert (h x hx).mul (k x hx) using 1
  ring

theorem Euler.pow {f : ℝ → ℝ} {u : ℝ} (h : Euler f u) (n : ℕ) :
    Euler (fun x => f x ^ n) (n*u) := by
  induction n with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul]; exact Euler.const 1
  | succ n ih => simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h

theorem mon_euler (c u v : ℕ) : Euler (mon c u v) ((u:ℝ) - v) := by
  have he : Euler (fun x => -x) 1 := by
    intro x hx
    convert (hasDerivAt_id' x).neg using 1
    field_simp
  have hf : Euler (fun x => -12/x) (-1) := by
    intro x hx
    convert (hasDerivAt_const x (-12:ℝ)).div (hasDerivAt_id' x) hx.ne' using 1
    field_simp
    ring
  unfold mon
  simpa only [mul_one,mul_neg,zero_add,sub_eq_add_neg] using
    ((Euler.const (c:ℝ)).mul (he.pow u)).mul (hf.pow v)

end
end Coverage.Sep
