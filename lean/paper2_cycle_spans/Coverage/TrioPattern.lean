import Coverage.TrioQuiet
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

def trioMask (p q : ℕ) (r : ℕ → ℕ) (i : ℕ) := decide (q+r i<p)

def trioD (p q t : ℕ) (r : ℕ → ℕ) :=
  ((range t).filter (fun i => trioMask p q r i=true)).card

theorem trio_total {p q M t : ℕ} {r : ℕ → ℕ}
    (b : ArcBand p q) (d : TrioPath p q M t r) (n : ℕ) :
    r 0+trioD p q n r*q+n*q = r n + n*p := by
  have hi := b.high
  induction n with
  | zero => simp [trioD]
  | succ n ih =>
    have he : trioD p q (n+1) r=trioD p q n r + if q+r n<p then 1 else 0 := by
      simp only [trioD,card_filter,sum_range_succ,trioMask,decide_eq_true_eq]
    rw [he,add_mul,Nat.succ_mul,Nat.succ_mul,d.step,arcJump]
    split_ifs <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

theorem trio_pattern {p q M t : ℕ} {r : ℕ → ℕ}
    (b : ArcBand p q) (d : TrioPath p q M t r) (ht : 1000≤t) :
    (∀ i, trioMask p q r i=false → trioMask p q r (i+1)=true) ∧
    (∀ i, trioMask p q r i=true → trioMask p q r (i+1)=true → trioMask p q r (i+2)=false) ∧
    80*trioD p q t r≤47*t := by
  have hi := b.high
  have hl := b.low
  refine ⟨?_,?_,?_⟩
  · intro i
    have := d.valid i
    simp only [trioMask,decide_eq_false_iff_not,decide_eq_true_eq,d.step,arcJump]
    split <;> omega
  · intro i
    have := d.valid i
    simp only [trioMask,decide_eq_false_iff_not,decide_eq_true_eq,show i+2=i+1+1 by rfl,
      d.step,arcJump]
    split_ifs <;> omega
  have he := trio_total b d t
  have hq := d.valid t
  have hu : 500*trioD p q t r≤293*t+500 := by
    apply le_of_lt
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    linarith only [he,hq,Nat.mul_le_mul_left t hi.le,Nat.zero_le (r 0)]
  omega
end
end Coverage.Direct
