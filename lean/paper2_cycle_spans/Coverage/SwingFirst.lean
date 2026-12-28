import Coverage.SwingGuard
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem swing_first_of (S : type_of% @swing_guard) (H : type_of% @seven_half) (U : type_of% @seven_upper) (K : type_of% @yard_fork) (P : type_of% @swing_plus)
    {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j)
    {r e : ℕ} (hr : TurnEven (3^(q+1)*j) r e) :
    e%4=0 ∧ x≤e/4 ∧ RollHit (9*m+2) (e/4) ∧
      SpurAt (3*m) (9*(e/4)+2) ∧ SpurAt (3*m) (3^(q+1)*j+1) := by
  have hp : 0<3^(q+1)*j := by have := h.parity (q+1);omega
  obtain ⟨a,c,d,f⟩ := S b (H h) hp (U h (K b h).1) hr
  exact ⟨a,c,d,f,P h⟩

theorem swing_first {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j)
    {r e : ℕ} (hr : TurnEven (3^(q+1)*j) r e) :
    e%4=0 ∧ x≤e/4 ∧ RollHit (9*m+2) (e/4) ∧
      SpurAt (3*m) (9*(e/4)+2) ∧ SpurAt (3*m) (3^(q+1)*j+1) :=
  swing_first_of swing_guard seven_half seven_upper yard_fork swing_plus b h hr

end
end Coverage.Direct
