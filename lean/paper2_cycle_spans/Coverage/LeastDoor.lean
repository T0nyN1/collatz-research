import Coverage.LowDoorFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def HighEntry (x m i b Q : ℕ) : Prop :=
  i≤4*m ∧ F i x=b ∧ x≤b ∧ b<2*x ∧ b%4=3 ∧
  T b=Q ∧ F (i+1) x=Q ∧ 2*x≤Q ∧ Q<3*x ∧
  (Q%24=11 ∨ Q%24=17 ∨ Q%24=23) ∧
  (∃ r, FirstEven b r ∧ F r b%4=2 ∧ F (r+3) (2*b+1)=F (r+2) b) ∧
  (∃ t z v, ForkSweep .S (b/2) t z v ∧ (z=.W ∨ z=.V ∨ z=.D ∨ z=.G) ∧ z.outside v)

theorem least_door_of (D : type_of% @low_door) (B : type_of% @low_door_fork)
    (R : type_of% @rearm_least) {x m : ℕ} (hx : LeastBad x) (hm : x≤3^m) :
    ∃ i b Q, HighEntry x m i b Q := by
  have hp : 1<x := by have := bad_large hx.1;omega
  rcases D hp hm (le_refl x) (by omega) (least_odd hx) with ⟨t,_,_,hl⟩|h
  · exact (hl.not_ge (hx.2 _ (hx.1.along t))).elim
  obtain ⟨k,_,hb,ht,ho,h₀,h₁,h₂⟩ := h
  have hv := hb k le_rfl
  rw [Nat.zero_add] at hv
  let i := arcTick x k
  let b := arcOdd x k
  have hi : F i x=b := rfl
  have hs : b%4=3 := ho
  obtain ⟨hn,hr⟩ := B hx (show Bad b from hx.1.along i) hv.2 hs
  have he : 2*T b=3*b+1 := by unfold T;split <;> omega
  have hv' : x≤b ∧ b<2*x := hv
  refine ⟨i,b,T b,ht,hi,hv.1,hv.2,ho,rfl,by rw [addF,hi];rfl,h₁,h₂,?_,hr,?_⟩
  · omega
  exact R (k:=0) (u:=b/2+1) hx hi (by norm_num;omega) (by norm_num;omega)

theorem least_door {x m : ℕ} (hx : LeastBad x) (hm : x≤3^m) :
    ∃ i b Q, HighEntry x m i b Q :=
  least_door_of low_door low_door_fork rearm_least hx hm

end
end Coverage.Direct
