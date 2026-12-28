import Coverage.Price
import Coverage.LowCheck
namespace Coverage.Pay
open Collatz Finset

def High (t x : ℕ) := ∀ i < t, M ≤ orbit T i x
def Simple (t x : ℕ) := Set.InjOn (fun i => orbit T i x) (range t : Finset ℕ)

def advance (w : Ticket) (x : ℕ) := if x%2=0 then e w else f w

def read : ℕ → Ticket → ℕ → Ticket
  | 0,w,_ => w
  | s+1,w,x => read s (advance w x) (T x)

noncomputable section

def rate (x : ℕ) : ℝ := if x%2=0 then 0 else 1/x

def capital : ℕ → ℕ → ℝ
  | 0,_ => 0
  | t+1,x => max (6/x) (capital t (T x)-rate x)

def due (t x : ℕ) := rate x + capital t x - capital (t-1) (T x)

def harmonic (t x : ℕ) := ∑ i ∈ range t, rate (orbit T i x)
def charge (t x i : ℕ) := due (t-i) (orbit T i x)

theorem pos_M : 0 < M := by decide
theorem m_big : 1024 ≤ M := by decide

theorem cap_nn (t x : ℕ) : 0 ≤ capital t x := by
  cases t with
  | zero => exact le_rfl
  | succ t => rw [capital]; exact le_max_of_le_left (by positivity)

theorem floor_cap {t x : ℕ} (ht : 0 < t) (hx : 0 < x) : 6 ≤ x*capital t x := by
  cases t with
  | zero => omega
  | succ t =>
    rw [capital,←div_le_iff₀' (by positivity)]
    exact le_max_left _ _

theorem charge_nn {t : ℕ} (ht : 0 < t) (x : ℕ) : 0 ≤ due t x := by
  cases t with
  | zero => omega
  | succ t =>
    rw [due,Nat.add_sub_cancel,capital]
    linarith only [le_max_right (6/(x:ℝ)) (capital t (T x)-rate x)]

theorem active {t x : ℕ} (ht : 0 < t) (h : 0 < due t x) : capital t x = 6/x := by
  cases t with
  | zero => omega
  | succ t =>
    rw [due,Nat.add_sub_cancel,capital] at h
    rw [capital,max_eq_left]
    by_contra! hl
    rw [max_eq_right hl.le] at h
    linarith

theorem scaled_rate {x : ℕ} (hx : 0 < x) :
    (x:ℝ)*rate x = if x%2=0 then 0 else 1 := by
  unfold rate
  split
  · simp
  field_simp

theorem due_bound {t x : ℕ} (ht : 0 < t) (hx : 0 < x) : due t x ≤ 7/x := by
  by_cases h : 0 < due t x
  · rw [le_div_iff₀' (by positivity),due,active ht h,mul_sub,mul_add,scaled_rate hx]
    have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) x) (cap_nn (t-1) (T x))
    have h1 : (x:ℝ)*(6/x)=6 := by field_simp
    rw [h1]
    split <;> linarith
  exact (le_of_not_gt h).trans (by positivity)

theorem telescope (t x : ℕ) : harmonic t x ≤ ∑ i ∈ range t, charge t x i := by
  let h := fun i => capital (t-i) (orbit T i x)
  have he (i : ℕ) : charge t x i = rate (orbit T i x) + (h i - h (i+1)) := by
    unfold charge due h
    rw [orbit_succ',Nat.sub_sub,add_sub_assoc]
  simp only [he,sum_add_distrib,sum_range_sub',harmonic]
  have h1 : h t=0 := by simp [h,capital]
  rw [h1,sub_zero]
  exact le_add_of_nonneg_right (cap_nn _ _)

end
end Coverage.Pay
