import Coverage.YardPrice
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio


theorem yard_offset_of (K : type_of% @yard_fork)
    {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j) :
    (3^(q+1)*j%4=1 → RollHit (9*m+2) (3^q*j-1)) ∧
    (3^(q+1)*j%4=3 → RollHit (9*m+2) (3^(q+2)*j-1)) := by
  have ht := (K b h).2
  rw [pow_succ' 3 q,mul_assoc] at ht
  rw [pow_succ' 3 (q+1),pow_succ' 3 q,mul_assoc 3 (3^q) j,mul_assoc 3 (3*3^q) j,mul_assoc 3 (3^q) j]
  generalize 3^q*j=y at ht ⊢
  constructor
  · intro hy
    refine ht.trans ⟨2,2,?_⟩
    change T (T (3*y-1))=T (T (y-1))
    unfold T;split_ifs <;> omega
  · intro hy
    refine ht.trans ⟨2,2,?_⟩
    change T (T (3*y-1))=T (T (3*(3*y)-1))
    unfold T;split_ifs <;> omega

theorem yard_offset {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j) :
    (3^(q+1)*j%4=1 → RollHit (9*m+2) (3^q*j-1)) ∧
    (3^(q+1)*j%4=3 → RollHit (9*m+2) (3^(q+2)*j-1)) :=
  yard_offset_of yard_fork b h

end
end Coverage.Direct
