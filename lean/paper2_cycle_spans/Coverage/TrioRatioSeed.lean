import Coverage.TrioClockTotal

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


/-- The two components move at the same cost but can witness their arrivals separately. -/
def RatioPair (b w n : ℕ) : Prop :=
  (FlowBridge (3*b) (9*w+2) n ∧ FlowBridge b w n) ∨
  (FlowBridge (3*b) w n ∧ FlowBridge b (9*w+2) n)

theorem FlowBridge.prepend {x y z n t : ℕ} (h : FlowBridge y z n) (e : F t x=y) :
    FlowBridge x z (t+n) := by
  obtain ⟨i,he,hi⟩ := h
  refine ⟨i,?_,hi⟩
  rw [add_assoc,addF t,e,he]

theorem ratio_large {b : ℕ} (hf : ¬RollHit (3*b) b) : 8≤b := by
  by_contra! h
  apply hf
  interval_cases b
  · exact ⟨0,0,rfl⟩
  · exact ⟨5,0,by decide⟩
  · exact ⟨6,1,by decide⟩
  · exact ⟨13,5,by decide⟩
  · exact ⟨7,2,by decide⟩
  · exact ⟨12,4,by decide⟩
  · exact ⟨14,6,by decide⟩
  · exact ⟨6,11,by decide⟩

theorem ratio_flip_of (Arg0 : type_of% @first_even) (Arg1 : type_of% @stack_fork) (Arg2 : type_of% @flow_order_even) {b n D : ℕ} (hf : ¬RollHit (3*b) b) (hd : 9≤D)
    (hh : F (n+1) (3*b)=F 1 D) (hl : F n b=3*D+2) :
    ∃ w t, 0<t ∧ RatioPair b w t := by
  obtain ⟨r,hr⟩ := Arg0 D
  have he : F (n+(r+2)) (3*b)=F (r+2) D := by
    rw [show n+(r+2)=n+1+(r+1) by omega,addF (n+1),hh,←addF,
      show 1+(r+1)=r+2 by omega]
  have hg : F (n+(r+2)) b=F (r+2) (3*D+2) := by rw [addF n,hl]
  rcases Arg1 hr with ⟨_,_,ha⟩|⟨_,ha⟩
  · have hw := Arg2 hd hr
    refine ⟨F (r+2) D,n+(r+2),by omega,Or.inr ⟨⟨0,he,hw⟩,⟨0,hg.trans ha,?_⟩⟩⟩
    change 2<9*F (r+2) D+2
    omega
  exact False.elim (hf ⟨_,_,he.trans (hg.trans ha).symm⟩)

theorem ratio_flip {b n D : ℕ} (hf : ¬RollHit (3*b) b) (hd : 9≤D)
    (hh : F (n+1) (3*b)=F 1 D) (hl : F n b=3*D+2) :
    ∃ w t, 0<t ∧ RatioPair b w t :=
  ratio_flip_of first_even stack_fork flow_order_even hf hd hh hl

theorem ratio_stay_of (Arg0 : type_of% @ratio_large) (Arg1 : type_of% @stack_fork) (Arg2 : type_of% @flow_order_even) {b r : ℕ} (hf : ¬RollHit (3*b) b) (hr : FirstEven (3*b) r)
    (he : F r (3*b)%4=2) : RatioPair b b 0 := by
  have hb := Arg0 hf
  have hg := (Arg1 hr).resolve_left (by intro h;have := h.1;omega)
  have hh := hg.2
  rw [show 3*(3*b)+2=9*b+2 by omega] at hh
  refine Or.inl ⟨⟨r+2,by rw [zero_add,hh],?_⟩,⟨0,rfl,by change 2<b;omega⟩⟩
  rw [hh]
  exact Arg2 (by omega) hr

theorem ratio_stay {b r : ℕ} (hf : ¬RollHit (3*b) b) (hr : FirstEven (3*b) r)
    (he : F r (3*b)%4=2) : RatioPair b b 0 :=
  ratio_stay_of ratio_large stack_fork flow_order_even hf hr he

end
end Coverage.GcdAttack.Trio

