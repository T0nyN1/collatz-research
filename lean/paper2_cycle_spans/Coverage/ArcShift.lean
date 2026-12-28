import Coverage.StrictGain
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def arcJump (p q r : ℕ) := if p ≤ q+r then q+r-p else 2*q+r-p

def arcFac (p q r : ℕ) : ℤ := if p ≤ q+r then 2 else 4

def ArcRule (p q : ℕ) (f g : ℕ → ℤ) :=
  ∀ r < q, arcFac p q r * f (arcJump p q r) = 3*f r+g r

structure ArcBand (p q : ℕ) : Prop where
  size : 306 ≤ q
  low : 1584*q < 1000*p
  high : 1000*p < 1586*q
  reach : ∀ r < q, ∀ s < q, ∃ t ≤ q, (arcJump p q)^[t] r = s

def arcAt (q j r : ℕ) := if j ≤ r then r-j else q+r-j
def arcSc (j r : ℕ) : ℤ := if j ≤ r then 1 else 2
def arcShift (q j : ℕ) (f : ℕ → ℤ) (r : ℕ) := arcSc j r * f (arcAt q j r)

theorem arc_lt {p q r : ℕ} (h : ArcBand p q) (hr : r<q) : arcJump p q r < q := by
  have := h.low
  unfold arcJump
  split <;> omega

theorem arc_at_lt {q j r : ℕ} (hj : j ≤ q) (hr : r<q) : arcAt q j r < q := by
  unfold arcAt
  split <;> omega

theorem arc_shift {p q j : ℕ} {f g : ℕ → ℤ} (h : ArcBand p q) (hj : j ≤ q)
    (hd : ArcRule p q f g) : ArcRule p q (arcShift q j f) (arcShift q j g) := by
  intro r hr
  have lo := h.low
  have hi := h.high
  have hi₁ : arcAt q j (arcJump p q r) = arcJump p q (arcAt q j r) := by
    unfold arcAt arcJump
    split_ifs <;> omega
  have hi₂ : arcFac p q r * arcSc j (arcJump p q r) =
      arcSc j r * arcFac p q (arcAt q j r) := by
    unfold arcSc arcFac arcAt arcJump
    split_ifs <;> first | rfl | omega
  unfold arcShift
  rw [hi₁,←mul_assoc,hi₂,mul_assoc,hd _ (arc_at_lt hj hr)]
  ring
end
end Coverage.Direct
