import Coverage.TrioClockCut

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem flow_advance_ordered_of (Arg0 : type_of% @flow_order_up) (Arg1 : type_of% @flow_order_down) (Arg2 : type_of% @flow_order_primary) (Arg3 : type_of% @flow_order_adj) {s v u : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hf : ¬RollHit (9*v+2) v) : FlowOrdered v := by
  let p := 3^(s-1)*u
  have hp : 3^(s-1)*u=p := rfl
  have ho : p%2=1 := by rw [←hp,Nat.mul_mod,hu,Nat.pow_mod];norm_num
  have hg : 81≤p := flow_order_head hs hu
  have ha : 3^s*u=3*p := by
    rw [←hp,←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤s)]
  by_cases ht : p%4=3
  · by_cases he : 3^s*u%8=1
    · obtain ⟨hr,hg'⟩ := flow_first_one he
      exact Arg0 hs hv hu hr hg'
    · have hd : 3^s*u=4^1*(3^s*u/4)+1 := by rw [pow_one];omega
      exact Arg2 hs hv hu (by decide) hd (by omega) hf
  by_cases hi : p%8=5
  · obtain ⟨r,hr⟩ := first_even (3^s*u)
    by_cases he : F r (3^s*u)%4=2
    · exact Arg0 hs hv hu hr he
    have hh : F r (3^s*u)%4=0 := by have := hr.1;omega
    have hd : 3^(s-1)*u=4*(p/4)+1 := by omega
    exact Arg1 hs hv hu hd (by omega) hr hh
  by_cases he : p%16=9
  · obtain ⟨hr,hi⟩ := flow_first_two (by omega : 3^s*u%16=11)
    exact Arg0 hs hv hu hr hi
  have hz : (p-1)/16≠0 := by omega
  obtain ⟨k,b,hb,hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz 4 (by decide)
  have hd : 3^(s-1)*u=4^(2+k)*b+1 := by
    rw [pow_add,mul_assoc,←hk,hp]
    norm_num
    omega
  exact Arg3 hs hv hu (by omega) hd hb hf

theorem flow_advance_ordered {s v u : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hf : ¬RollHit (9*v+2) v) : FlowOrdered v :=
  flow_advance_ordered_of flow_order_up flow_order_down flow_order_primary flow_order_adj hs hv hu hf

/-- The arm arriving first at one loses at least n time units, in either orientation. -/
theorem flow_advance_of (Arg0 : type_of% @flow_advance_ordered) (Arg1 : type_of% @FlowOrdered.advance) {s v u : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hf : ¬RollHit (9*v+2) v) : ∃ w n, 0<n ∧ FlowAdvance v w n := by
  exact Arg1 (Arg0 hs hv hu hf)

theorem flow_advance {s v u : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hf : ¬RollHit (9*v+2) v) : ∃ w n, 0<n ∧ FlowAdvance v w n :=
  flow_advance_of flow_advance_ordered FlowOrdered.advance hs hv hu hf

theorem FlowAdvance.clock_of (Arg0 : type_of% @FlowBridge.clock) {v w n L : ℕ} (h : FlowAdvance v w n)
    (hl : F L (9*v+2)=1 ∨ F L v=1) :
    n<L ∧ (F (L-n) (9*w+2)=1 ∨ F (L-n) w=1) := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hl with hl|hl
  · exact ⟨((Arg0 h₁) hl).1,Or.inl ((Arg0 h₁) hl).2⟩
  · exact ⟨((Arg0 h₂) hl).1,Or.inr ((Arg0 h₂) hl).2⟩
  · exact ⟨((Arg0 h₁) hl).1,Or.inr ((Arg0 h₁) hl).2⟩
  · exact ⟨((Arg0 h₂) hl).1,Or.inl ((Arg0 h₂) hl).2⟩

theorem FlowAdvance.clock {v w n L : ℕ} (h : FlowAdvance v w n)
    (hl : F L (9*v+2)=1 ∨ F L v=1) :
    n<L ∧ (F (L-n) (9*w+2)=1 ∨ F (L-n) w=1) :=
  FlowAdvance.clock_of FlowBridge.clock h hl

end
end Coverage.GcdAttack.Trio

