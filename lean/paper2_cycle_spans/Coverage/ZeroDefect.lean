import Coverage.Trim
namespace Coverage.Pay
open Collatz InverseBudget InverseBarrier

theorem competing_of (R : type_of% @ratio) {t x a s : ℕ}
    (hx : 0 < x) (hh : High t x) (hs : OddSimple t x)
    (hc : orbit T s a = orbit T t x) :
    100 * 2^t * 3^odds s a * a < 191 * 2^s * 3^odds t x * x := by
  have hu := odd_ratio_of R hx hh hs
  have hl : 3^odds s a * a ≤ 2^s * orbit T t x := by
    rw [←hc,expansion];omega
  linarith only [Nat.mul_le_mul_left (100*2^t) hl,
    Nat.mul_lt_mul_of_pos_left hu (by positivity : 0 < 2^s)]

/-- No assumption on the history or distinctness of the competing start. -/
theorem competing {t x a s : ℕ} (hx : 0 < x) (hh : High t x) (hs : OddSimple t x)
    (hc : orbit T s a = orbit T t x) :
    100 * 2^t * 3^odds s a * a < 191 * 2^s * 3^odds t x * x :=
  competing_of ratio hx hh hs hc

theorem zero_defect_of (R : type_of% @ratio) (C : type_of% @low_check) :
    ∀ {t x a s : ℕ}, LeastBad x → OddSimple t x → orbit T s a = orbit T t x →
    x ≤ a ∧ 100 * 2^t * 3^odds s a * a < 191 * 2^s * 3^odds t x * x ∧
    (odds t x ≤ odds s a → t ≤ s) ∧
    (odds s a = odds t x → s = t → 100*a < 191*x ∧ a%2=1) := by
  intro t x a s hx hs hc
  have hb : Bad a := bad_back (t:=s) (by rw [hc]; exact hx.1.along _)
  have ha := hx.2 _ hb
  have hh : High t x := fun i _ => low_floor C (hx.1.along i)
  have hg := competing_of R hx.1.1 hh hs hc
  refine ⟨ha,hg,?_,?_⟩
  · intro ho
    by_contra! h
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show s+1 ≤ t from h)
    rw [pow_succ] at hl
    have hk := Nat.pow_le_pow_right (by decide : 0 < 3) ho
    have hu := Nat.mul_le_mul (Nat.mul_le_mul hl hk) ha
    linarith only [hg,hu,Nat.zero_le (2^s * 3^odds t x * x)]
  · intro ho he
    rw [ho,he] at hg
    have hh' : 100*a < 191*x := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^t*3^odds t x)
      linarith only [hg]
    refine ⟨hh',?_⟩
    have h1 := hx.2 _ hb.next
    unfold T at h1
    split at h1 <;> omega

theorem zero_defect {t x a s : ℕ} (hx : LeastBad x)
    (hs : OddSimple t x) (hc : orbit T s a = orbit T t x) :
    x ≤ a ∧ 100 * 2^t * 3^odds s a * a < 191 * 2^s * 3^odds t x * x ∧
    (odds t x ≤ odds s a → t ≤ s) ∧
    (odds s a = odds t x → s = t → 100*a < 191*x ∧ a%2=1) :=
  zero_defect_of ratio low_check hx hs hc

/-- A nondecreasing lower bound on a finite prefix cannot replace minimality. -/
theorem local_control :
    (∀ i : Fin 6, 79 ≤ orbit T i.val 79) ∧
    orbit T 5 39 = orbit T 6 79 ∧ odds 5 39 = odds 6 79 ∧ 5 < 6 := by
  decide +kernel

end Coverage.Pay
