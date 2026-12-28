import Coverage.TurnBan
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem turn_param {m D u : ℕ} (hd : 1≤D) (hm : m+1=8^D*u) (hu : u%4=3) :
    ∃ A, TurnRoll m D u A := by
  have hj (k : ℕ) : 9^k*u%4=3 := by
    induction k with
    | zero => simpa using hu
    | succ k ih => rw [pow_succ',mul_assoc];omega
  have := hj D
  exact ⟨(3*(9^D*u)-5)/4,hd,hm,by omega⟩

theorem turn_limit_of (O : type_of% @turn_origin) (S : type_of% @turn_start) (G : type_of% @turn_gate) (P : type_of% @turn_stop) (B : type_of% @turn_ban)
    {x m D u : ℕ} (hx : LeastBad x) (b : RollBase x m)
    (hd : 1≤D) (hm : m+1=8^D*u) (hu : u%4=3) :
    ∃ A, TurnRoll m D u A ∧ (∀ l, ¬TurnEnd A l) ∧
      ∃ r v t w, TurnEven A r (4*v) ∧ RollHit x (9*v+2) ∧ RollHit v (3*m-2) ∧
        TurnTrace v t w ∧ TurnOut w ∧ TurnResidue w := by
  obtain ⟨A,h⟩ := turn_param hd hm hu
  have hl := (b.range hx).2.2.1
  have hn (l : ℕ) : ¬TurnEnd A l := by
    intro g
    obtain ⟨_,ha,hb⟩ := O h hl b.hit g
    exact ha.not_ge (hx.2 _ (hb.bad hx.1))
  refine ⟨A,h,hn,?_⟩
  obtain ⟨r,e,hr⟩ := turn_exists A
  obtain ⟨he,h₁,h₂⟩ := (G hr).resolve_left (fun g => hn _ (.early hr g.1))
  obtain ⟨ha,hc,hz,hlow⟩ := S (h.data hl)
  have hs := h.floor
  rw [show (6*m+1-5)/2=3*m-2 by omega] at ha hc hlow
  have hi : RollHit x (9*(e/4)+2) := by
    apply b.source.trans
    exact ⟨3*D+3+(r+2),0,by rw [addF (3*D+3),hz,h₁];rfl⟩
  have hj : RollHit (e/4) (3*m-2) :=
    ⟨0,3*D+2+(r+2),by rw [addF (3*D+2),hlow,h₂];rfl⟩
  obtain ⟨t,w,ht,hw⟩ := P hx (hi.bad hx.1) ⟨_,ha,hc,hj⟩
  exact ⟨r,e/4,t,w,by rwa [show 4*(e/4)=e by omega],hi,hj,ht,hw,B hw⟩

theorem turn_limit {x m D u : ℕ} (hx : LeastBad x) (b : RollBase x m)
    (hd : 1≤D) (hm : m+1=8^D*u) (hu : u%4=3) :
    ∃ A, TurnRoll m D u A ∧ (∀ l, ¬TurnEnd A l) ∧
      ∃ r v t w, TurnEven A r (4*v) ∧ RollHit x (9*v+2) ∧ RollHit v (3*m-2) ∧
        TurnTrace v t w ∧ TurnOut w ∧ TurnResidue w :=
  turn_limit_of turn_origin turn_start turn_gate turn_stop turn_ban hx b hd hm hu

end
end Coverage.Direct
