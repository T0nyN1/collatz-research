import Coverage.TurnPath
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem turn_meet_of (P : type_of% @turn_path) (S : type_of% @turn_step)
    {v t w : ℕ} (h : TurnTrace v t w) {l e : ℕ} (s : TurnPass w l e) (he : e%4=2) :
    F (t+l) (9*v+2)=F (t+l) v := by
  obtain ⟨hl,hg⟩ := S s
  have hm := (hg.resolve_right (by intro hi;have := hi.1;omega)).2
  rcases P h l hl with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb,hm]

theorem turn_meet {v t w : ℕ} (h : TurnTrace v t w) {l e : ℕ} (s : TurnPass w l e) (he : e%4=2) :
    F (t+l) (9*v+2)=F (t+l) v :=
  turn_meet_of turn_path turn_step h s he

end
end Coverage.Direct
