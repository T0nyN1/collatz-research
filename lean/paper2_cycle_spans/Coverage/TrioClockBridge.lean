import Coverage.TrioFlowTotal

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- The common value precedes the terminal orbit; the witness may be arbitrarily late. -/
def FlowBridge (z y n : ℕ) : Prop := ∃ i, F (n+i) z=F i y ∧ 2<F i y

theorem FlowBridge.hit {z y n : ℕ} (h : FlowBridge z y n) : RollHit z y := by
  obtain ⟨i,he,_⟩ := h
  exact ⟨_,_,he⟩

theorem FlowBridge.positive {z y n : ℕ} (h : FlowBridge z y n) : 0<y := by
  obtain ⟨i,_,hi⟩ := h
  by_contra! hh
  rw [show y=0 by omega] at hi
  have hd : ∀ j, F j 0=0 := by
    intro j
    induction j with
    | zero => rfl
    | succ i ih => rw [addF i 1,ih];decide
  rw [hd] at hi
  omega

theorem FlowBridge.clock {z y n L : ℕ} (h : FlowBridge z y n) (hl : F L z=1) :
    n<L ∧ F (L-n) y=1 := by
  obtain ⟨i,he,hi⟩ := h
  have hg : n+i<L := by
    by_contra! hh
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
    rw [hk,addF,hl] at he
    have hk' : F k 1=1 ∨ F k 1=2 := Coverage.one_small k
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hg.le
  have ht : L-n=i+k := by omega
  rw [hk,addF,he] at hl
  exact ⟨by omega,by rw [ht,addF];exact hl⟩

theorem FlowBridge.join {z y q n m : ℕ} (h : FlowBridge z y n) (g : FlowBridge y q m) :
    FlowBridge z q (n+m) := by
  obtain ⟨i,he,hi⟩ := h
  obtain ⟨j,hf,hj⟩ := g
  rcases le_total i (m+j) with hh|hh
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
    refine ⟨j,?_,hj⟩
    rw [add_assoc,hk,←add_assoc,addF (n+i),he,←addF,hk.symm,hf]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
  have hc : F i y=F (j+k) q := by rw [hk,addF (m+j),hf,addF j]
  refine ⟨j+k,?_,by rwa [←hc]⟩
  rw [add_assoc,←add_assoc m j k,←hk,he,hc]

def FlowAdvance (v w n : ℕ) : Prop :=
  (FlowBridge (9*v+2) (9*w+2) n ∧ FlowBridge v w n) ∨
  (FlowBridge (9*v+2) w n ∧ FlowBridge v (9*w+2) n)

theorem FlowAdvance.positive {v w n : ℕ} (h : FlowAdvance v w n) : 0<w := by
  rcases h with ⟨_,h⟩|⟨h,_⟩ <;> exact h.positive

theorem FlowAdvance.join {v w z n m : ℕ} (h : FlowAdvance v w n)
    (g : FlowAdvance w z m) : FlowAdvance v z (n+m) := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases g with ⟨g₁,g₂⟩|⟨g₁,g₂⟩
  · exact Or.inl ⟨h₁.join g₁,h₂.join g₂⟩
  · exact Or.inr ⟨h₁.join g₁,h₂.join g₂⟩
  · exact Or.inr ⟨h₁.join g₂,h₂.join g₁⟩
  · exact Or.inl ⟨h₁.join g₂,h₂.join g₁⟩

theorem FlowAdvance.hit {v w n : ℕ} (h : FlowAdvance v w n)
    (hw : RollHit (9*w+2) w) : RollHit (9*v+2) v := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact h₁.hit.trans (hw.trans h₂.hit.symm)
  · exact h₁.hit.trans (hw.symm.trans h₂.hit.symm)

theorem flow_advance_reverse {v w n : ℕ} (hf : ¬RollHit (9*v+2) v) (hw : 0<w)
    (hh : F n (9*v+2)=w) (hl : F n v=9*w+2) :
    FlowBridge (9*v+2) w n ∧ FlowBridge v (9*w+2) n := by
  have hp : 2<w := by
    by_contra! h
    have hx : RollHit w (9*w+2) := by
      interval_cases w
      · exact ⟨0,10,by decide⟩
      · exact ⟨1,6,by decide⟩
    exact hf (RollHit.trans ⟨n,0,hh⟩ (hx.trans ⟨0,n,hl.symm⟩))
  exact ⟨⟨0,hh,hp⟩,⟨0,hl,by change 2<9*w+2;omega⟩⟩

end
end Coverage.GcdAttack.Trio

