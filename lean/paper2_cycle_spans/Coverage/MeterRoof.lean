import Coverage.MeterLong
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_roof_of (B : type_of% @RollHit.trans) (D : type_of% @flow_first)
    {x v s u : ℕ} (hs : 5≤s) (hu : u%2=1) (hv : v=4^s*u+1)
    (hc : (RollHit x (9*v+2) ∧ 3^s*u<x) ∨
          (RollHit x v ∧ 3^(s-1)*u<x)) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a := by
  obtain ⟨hh,hl⟩ := D hs hv hu (by decide : 0<1)
  have hp : 0<u := by omega
  rcases hc with ⟨hx,ha⟩|⟨hx,ha⟩
  · exact ⟨3^s*u,by positivity,ha,B hx ⟨_,_,hh⟩⟩
  have ho : 3^(s-1)*u%2=1 := by rw [Nat.mul_mod,hu,Nat.pow_mod];norm_num
  have he : 3^s*u=3*(3^(s-1)*u) := by
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤s)]
  have ht : F 1 (3^s*u+1)=F 1 (3^(s-1)*u) := by
    change T _=T _
    unfold T;split_ifs <;> omega
  exact ⟨3^(s-1)*u,by positivity,ha,B hx ⟨_,_,hl.trans ht⟩⟩

theorem meter_roof {x v s u : ℕ} (hs : 5≤s) (hu : u%2=1) (hv : v=4^s*u+1)
    (hc : (RollHit x (9*v+2) ∧ 3^s*u<x) ∨
          (RollHit x v ∧ 3^(s-1)*u<x)) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a :=
  meter_roof_of RollHit.trans flow_first hs hu hv hc

end
end Coverage.Direct
