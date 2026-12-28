import Coverage.SwingPlus
import Coverage.YardHit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem swing_guard_of (G : type_of% @turn_gate)
    {x m y r e : ℕ} (b : Yard x m) (g : RollHit (9*m+2) y)
    (hy : 0<y) (k : SpurAt (3*m) (3*y+2)) (hr : TurnEven y r e) :
    e%4=0 ∧ x≤e/4 ∧ RollHit (9*m+2) (e/4) ∧ SpurAt (3*m) (9*(e/4)+2) := by
  rcases G hr with ⟨_,he⟩|⟨hd,hh,hl⟩
  · exact (yard_block b (g.trans ⟨_,_,he.symm⟩) k).elim
  have hg : RollHit (9*m+2) (e/4) := g.trans ⟨_,0,hl⟩
  have hw := posF hy (r+2)
  rw [hl] at hw
  obtain ⟨a,ha,hb,i,hi⟩ := k
  exact ⟨hd,b.floor hw hg,hg,a,ha,hb,i+(r+2),by rw [addF i,hi,hh]⟩

theorem swing_guard {x m y r e : ℕ} (b : Yard x m) (g : RollHit (9*m+2) y)
    (hy : 0<y) (k : SpurAt (3*m) (3*y+2)) (hr : TurnEven y r e) :
    e%4=0 ∧ x≤e/4 ∧ RollHit (9*m+2) (e/4) ∧ SpurAt (3*m) (9*(e/4)+2) :=
  swing_guard_of turn_gate b g hy k hr

end
end Coverage.Direct
