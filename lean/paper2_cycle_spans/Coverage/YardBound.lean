import Coverage.YardToll
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio


theorem yard_bound_of (T₁ : type_of% @yard_toll)
    {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j) :
    80≤D := by
  have ht := (T₁ b h).2
  have := b.low
  by_contra! hd
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show D≤79 by omega)
  have hl : 9^D*8^k≤11264*8^D*8^k := by
    calc
      _ ≤ 9^D*9^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)
      _ = 9^79 := by rw [←pow_add,←hk]
      _ ≤ 11264*8^79 := by decide
      _ = 11264*8^D*8^k := by rw [mul_assoc,←pow_add,←hk]
  have he := Nat.mul_le_mul_right u (Nat.le_of_mul_le_mul_right hl (by positivity))
  rw [mul_assoc 11264,←h.rise] at he
  have := h.lower
  omega

theorem yard_bound {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j) :
    80≤D :=
  yard_bound_of yard_toll b h

end
end Coverage.Direct
