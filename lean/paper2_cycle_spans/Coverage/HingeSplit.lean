import Coverage.HingeGate
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

abbrev Wing (x L q f m : ℕ) :=
  Band x L (4+2*q) (9*(3^q*f)+2) (9*(3^q*m)) (3*(3^q*f)+2) (3*(3^q*m))

theorem hinge_split {x L q f m : ℕ} (e : Wing x L q f (2*m))
    (o : Wing x L q (f+m) (2*m)) : Wing x L q f m := by
  intro n t ht
  rcases Nat.even_or_odd' n with ⟨k,h|h⟩
  · apply e k (t:=t)
    rw [h] at ht
    convert ht using 1 <;> ring
  apply o k (t:=t)
  rw [h] at ht
  convert ht using 1 <;> ring

end
end Coverage.Direct
