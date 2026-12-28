import Coverage.SwingPivot
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem swing_second_of (P : type_of% @swing_pivot) (G : type_of% @swing_guard)
    {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j)
    {A s v : ℕ} (he : A=3^(q+1)*j) (hc : A%4=1)
    (hr : TurnEven ((3*A+1)/8) s v) :
    v%4=0 ∧ x≤v/4 ∧ RollHit (9*m+2) (v/4) ∧ SpurAt (3*m) (9*(v/4)+2) := by
  obtain ⟨ha,_,hw,_,hp⟩ := P b h he hc
  exact G b hw (by omega) hp hr

theorem swing_second {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j)
    {A s v : ℕ} (he : A=3^(q+1)*j) (hc : A%4=1)
    (hr : TurnEven ((3*A+1)/8) s v) :
    v%4=0 ∧ x≤v/4 ∧ RollHit (9*m+2) (v/4) ∧ SpurAt (3*m) (9*(v/4)+2) :=
  swing_second_of swing_pivot swing_guard b h he hc hr

end
end Coverage.Direct
