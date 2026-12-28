import Coverage.SevenLeast
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem seven_drop_of (L : type_of% @seven_least)
    {m D u q j : ℕ} (h : SevenData m D u q j)
    (he : ¬(SevenShape q j ∧ 8192*(3*m+1)+1≤9^D*u ∧ 86≤D)) :
    ∃ v, v<m ∧ RollHit (9*m+2) (9*v+2) := by
  by_contra! hn
  apply he
  apply L _ h (x:=9*m+2)
  exact ⟨RollHit.refl _,fun v hv => by
    by_contra! he
    exact hn v he hv⟩

theorem seven_drop {m D u q j : ℕ} (h : SevenData m D u q j)
    (he : ¬(SevenShape q j ∧ 8192*(3*m+1)+1≤9^D*u ∧ 86≤D)) :
    ∃ v, v<m ∧ RollHit (9*m+2) (9*v+2) :=
  seven_drop_of seven_least h he

end
end Coverage.Direct
