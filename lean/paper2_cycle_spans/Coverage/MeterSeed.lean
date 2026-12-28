import Coverage.MeterSix
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def MeterSide (x v g : ℕ) : Prop :=
  (RollHit x (9*v+2) ∧ g=v) ∨ (RollHit x v ∧ g=9*v+2)

structure Meter (x v g L : ℕ) : Prop where
  least : LeastBad x
  side : MeterSide x v g
  hit : F L g=1
  first : ∀ {w y j}, MeterSide x w y → F j y=1 → L≤j

theorem meter_seed_of (B : type_of% @roll_base) (R : type_of% @RollBase.range)
    {x : ℕ} (hx : LeastBad x) :
    ∃ v g L, Meter x v g L := by
  classical
  obtain ⟨m,b⟩ := B hx.1.1
  obtain ⟨hp,_,hl,_⟩ := R b hx
  have hm : ∃ t,F t m=1 := by
    by_contra! he
    have := hx.2 m ⟨hp,he⟩
    omega
  obtain ⟨t,ht⟩ := hm
  have h : ∃ i, ∃ v g, MeterSide x v g ∧ F i g=1 := ⟨t,m,m,Or.inl ⟨b.hit,rfl⟩,ht⟩
  obtain ⟨v,g,hv,hg⟩ := Nat.find_spec h
  exact ⟨v,g,Nat.find h,hx,hv,hg,fun {_ _ _} s e => Nat.find_min' h ⟨_,_,s,e⟩⟩

theorem meter_seed {x : ℕ} (hx : LeastBad x) :
    ∃ v g L, Meter x v g L :=
  meter_seed_of roll_base RollBase.range hx

end
end Coverage.Direct
