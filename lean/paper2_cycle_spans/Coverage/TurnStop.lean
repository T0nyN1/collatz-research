import Coverage.TurnHorizon
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

structure TurnOut (w : ℕ) : Prop where
  far : ¬RollHit (9*w+2) w
  last : ∀ l u, 0<l → ¬ TurnLink w l u
  avoid : ∀ k, F k (9*w+2)≠3*F k w+2 ∧ F k w≠3*F k (9*w+2)+2

theorem turn_link_bad {v t w : ℕ} (p : TurnLink v t w) (g : RollHit (9*w+2) w) :
    RollHit (9*v+2) v := by
  rcases p 1 (by decide) with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact RollHit.trans ⟨_,_,ha⟩ (g.trans ⟨_,_,hb.symm⟩)
  · exact RollHit.trans ⟨_,_,ha⟩ (g.symm.trans ⟨_,_,hb.symm⟩)

theorem turn_split (G : type_of% @turn_gate) {y z k : ℕ} (hp : F k y=3*F k z+2) :
    RollHit y z ∨ ∃ l u, 0<l ∧ F l y=9*u+2 ∧ F l z=u := by
  obtain ⟨r,e,hr⟩ := turn_exists (F k z)
  rcases G hr with ⟨_,ha⟩|⟨_,ha,hb⟩
  · exact Or.inl ⟨k+(r+2),k+(r+2),by rw [addF k,addF k,hp,ha]⟩
  · exact Or.inr ⟨k+(r+2),e/4,by omega,by rw [addF k,hp,ha],by rw [addF k,hb]⟩

theorem turn_stop_of (B : type_of% @turn_horizon) (P : type_of% @turn_path) (G : type_of% @turn_gate)
    {x v : ℕ} (hx : LeastBad x) (hb : Bad (9*v+2)) (hv : AltVia x v) :
    ∃ t w, TurnTrace v t w ∧ TurnOut w := by
  obtain ⟨L,hL⟩ := B hx hb hv
  have hm : ∃ t w, TurnTrace v t w ∧ (∀ l u, 0<l → ¬TurnLink w l u) := by
    by_contra! he
    have hh (k : ℕ) : ∃ t w, k≤t ∧ TurnTrace v t w := by
      induction k with
      | zero => exact ⟨0,v,le_rfl,.nil _⟩
      | succ n ih =>
        obtain ⟨t,w,hn,ht⟩ := ih
        obtain ⟨l,u,hl,hu⟩ := he t w ht
        exact ⟨t+l,u,by omega,.extra ht hl hu⟩
    obtain ⟨t,w,hl,ht⟩ := hh L
    exact hl.not_gt (hL ht)
  obtain ⟨t,w,ht,hs⟩ := hm
  have hf : ¬RollHit (9*w+2) w := by
    intro hg
    obtain ⟨a,_,hl,hh⟩ := hv
    exact hl.not_ge (hx.2 _ (((turn_link_bad (P ht) hg).trans hh).bad hb))
  refine ⟨t,w,ht,hf,hs,?_⟩
  intro k
  constructor <;> intro he
  · obtain ⟨l,u,hl,ha,hb⟩ := (turn_split G he).resolve_left hf
    exact hs l u hl (by
      intro i _;rw [addF l,addF l,ha,hb];exact Or.inl ⟨rfl,rfl⟩)
  · obtain ⟨l,u,hl,ha,hb⟩ := (turn_split G he).resolve_left (fun h => hf h.symm)
    exact hs l u hl (by
      intro i _;rw [addF l,addF l,ha,hb];exact Or.inr ⟨rfl,rfl⟩)

theorem turn_stop {x v : ℕ} (hx : LeastBad x) (hb : Bad (9*v+2)) (hv : AltVia x v) :
    ∃ t w, TurnTrace v t w ∧ TurnOut w :=
  turn_stop_of turn_horizon turn_path turn_gate hx hb hv

end
end Coverage.Direct
