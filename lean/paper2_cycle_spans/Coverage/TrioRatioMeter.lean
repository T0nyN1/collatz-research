import Coverage.TrioRatioTotal
import Coverage.MeterHalt

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


theorem meter_ratio_price_of (Arg0 : type_of% @ratio_reduce) (Arg1 : type_of% @FlowBridge.clock) {x v g L b j : ℕ} (p : Meter x v g L)
    (h : (RollHit x (3*b) ∧ F j b=1) ∨ (RollHit x b ∧ F j (3*b)=1)) :
    L≤j ∧ (L=j → b%2=1 ∧ ∃ r, FirstEven (3*b) r ∧ F r (3*b)%4=2) := by
  have hf : ¬RollHit (3*b) b := by
    intro z
    rcases h with ⟨h,e⟩|⟨h,e⟩
    · exact ((h.trans z).bad p.least.1).2 j e
    exact ((h.trans z.symm).bad p.least.1).2 j e
  have price {w n : ℕ} (q : RatioPair b w n) : L+n≤j := by
    have bound {y s : ℕ} (a : MeterSide x w y) (k : FlowBridge s y n) (e : F j s=1) :
        L+n≤j := by
      obtain ⟨hi,he⟩ := (Arg1 k) e
      have := p.first a he
      omega
    rcases h with ⟨h,e⟩|⟨h,e⟩ <;> rcases q with ⟨a,k⟩|⟨a,k⟩
    · exact bound (Or.inl ⟨h.trans a.hit,rfl⟩) k e
    · exact bound (Or.inr ⟨h.trans a.hit,rfl⟩) k e
    · exact bound (Or.inr ⟨h.trans k.hit,rfl⟩) a e
    exact bound (Or.inl ⟨h.trans k.hit,rfl⟩) a e
  rcases Arg0 hf with ⟨ho,hr,q⟩|⟨w,n,hj,q⟩
  · exact ⟨price q, fun _ => ⟨ho,hr⟩⟩
  have := price q
  exact ⟨by omega,by intro;omega⟩

theorem meter_ratio_price {x v g L b j : ℕ} (p : Meter x v g L)
    (h : (RollHit x (3*b) ∧ F j b=1) ∨ (RollHit x b ∧ F j (3*b)=1)) :
    L≤j ∧ (L=j → b%2=1 ∧ ∃ r, FirstEven (3*b) r ∧ F r (3*b)%4=2) :=
  meter_ratio_price_of ratio_reduce FlowBridge.clock p h

theorem meter_ratio_of (Arg0 : type_of% @FlowBridge.clock) (Arg1 : type_of% @meter_ratio_price) {x v g L b i : ℕ} (p : Meter x v g L)
    (h : (RollHit x (3*b) ∧ FlowBridge g b i) ∨ (RollHit x b ∧ FlowBridge g (3*b) i)) :
    i=0 ∧ b%2=1 ∧ ∃ r, FirstEven (3*b) r ∧ F r (3*b)%4=2 := by
  have e : i<L ∧ ((RollHit x (3*b) ∧ F (L-i) b=1) ∨
      (RollHit x b ∧ F (L-i) (3*b)=1)) := by
    rcases h with ⟨h,e⟩|⟨h,e⟩
    · obtain ⟨hi,hj⟩ := (Arg0 e) p.hit
      exact ⟨hi,Or.inl ⟨h,hj⟩⟩
    obtain ⟨hi,hj⟩ := (Arg0 e) p.hit
    exact ⟨hi,Or.inr ⟨h,hj⟩⟩
  obtain ⟨hi,hj⟩ := Arg1 p e.2
  exact ⟨by have := e.1;omega,hj (by omega)⟩

theorem meter_ratio {x v g L b i : ℕ} (p : Meter x v g L)
    (h : (RollHit x (3*b) ∧ FlowBridge g b i) ∨ (RollHit x b ∧ FlowBridge g (3*b) i)) :
    i=0 ∧ b%2=1 ∧ ∃ r, FirstEven (3*b) r ∧ F r (3*b)%4=2 :=
  meter_ratio_of FlowBridge.clock meter_ratio_price p h

theorem meter_ratio_exact_of (Arg0 : type_of% @ratio_large) (Arg1 : type_of% @meter_ratio) {x v g L b i : ℕ} (p : Meter x v g L)
    (h : (RollHit x (3*b) ∧ F i g=b) ∨ (RollHit x b ∧ F i g=3*b)) :
    i=0 ∧ b%2=1 ∧ ∃ r, FirstEven (3*b) r ∧ F r (3*b)%4=2 := by
  have hf : ¬RollHit (3*b) b := by
    intro z
    have hi : RollHit x g := by
      rcases h with ⟨h,e⟩|⟨h,e⟩
      · exact (h.trans z).trans ⟨0,i,e.symm⟩
      exact (h.trans z.symm).trans ⟨0,i,e.symm⟩
    exact (hi.bad p.least.1).2 L p.hit
  have hl := Arg0 hf
  apply Arg1 p
  rcases h with ⟨h,e⟩|⟨h,e⟩
  · exact Or.inl ⟨h,⟨0,e,by change 2<b;omega⟩⟩
  exact Or.inr ⟨h,⟨0,e,by change 2<3*b;omega⟩⟩

theorem meter_ratio_exact {x v g L b i : ℕ} (p : Meter x v g L)
    (h : (RollHit x (3*b) ∧ F i g=b) ∨ (RollHit x b ∧ F i g=3*b)) :
    i=0 ∧ b%2=1 ∧ ∃ r, FirstEven (3*b) r ∧ F r (3*b)%4=2 :=
  meter_ratio_exact_of ratio_large meter_ratio p h

theorem meter_ratio_two_of (Arg0 : type_of% @meter_out) (Arg1 : type_of% @ratio_two) (Arg2 : type_of% @meter_halt) {x v g L : ℕ} (p : Meter x v g L) : v%4≠2 := by
  intro h
  have hf := (Arg0 p).1.far
  have hv : v=2*(v/2) := by omega
  rw [hv] at hf
  obtain ⟨w,n,hn,ha⟩ := Arg1 (by omega) hf
  rw [←hv] at ha
  exact Arg2 p hn ha

theorem meter_ratio_two {x v g L : ℕ} (p : Meter x v g L) : v%4≠2 :=
  meter_ratio_two_of meter_out ratio_two meter_halt p

end
end Coverage.GcdAttack.Trio

