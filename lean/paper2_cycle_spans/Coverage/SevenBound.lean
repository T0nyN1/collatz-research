import Coverage.SevenToll
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem seven_bound_of (T₁ : type_of% @seven_toll)
    {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    86≤D := by
  have ht := T₁ b h
  by_contra! hd
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show D≤85 by omega)
  have hl : 9^D*8^k≤22528*8^D*8^k := by
    calc
      _ ≤ 9^D*9^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)
      _ = 9^85 := by rw [←pow_add,←hk]
      _ ≤ 22528*8^85 := by decide
      _ = 22528*8^D*8^k := by rw [mul_assoc,←pow_add,←hk]
  have he := Nat.mul_le_mul_right u (Nat.le_of_mul_le_mul_right hl (by positivity))
  rw [mul_assoc 22528,←h.rise] at he
  have := h.lower
  omega

theorem seven_bound {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    86≤D :=
  seven_bound_of seven_toll b h

end
end Coverage.Direct
