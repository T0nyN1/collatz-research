import Collatz.Basic.Defs
import Coverage.FirstFork
import Coverage.TrioFlowRoot
import Coverage.TrioFlowSum
import Coverage.TrioRollSeed
import Coverage.TrioStackGate
import FirstMerge.Branch
import InverseOpt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- T289 (audit copy): import block pruned; removed: Coverage.TrioFlowBound

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- The same amount of tail time is needed on both arms. -/
def FlowDelay (v w n r : ℕ) : Prop :=
  F (n+r) (9*v+2)=F r (9*w+2) ∧ F (n+r) v=F r w

theorem FlowDelay.later {v w n r : ℕ} (h : FlowDelay v w n r)
    {t : ℕ} (ht : r≤t) : FlowDelay v w n t := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le ht
  unfold FlowDelay
  rw [←add_assoc,addF (n+r) q,addF (n+r) q,h.1,h.2,addF r q,addF r q]
  exact ⟨rfl,rfl⟩

theorem FlowDelay.links {v w n r : ℕ} (h : FlowDelay v w n r) :
    RollHit (9*v+2) (9*w+2) ∧ RollHit v w :=
  ⟨⟨n+r,r,h.1⟩,⟨n+r,r,h.2⟩⟩

theorem FlowDelay.join {v w z n r m s : ℕ} (h : FlowDelay v w n r)
    (g : FlowDelay w z m s) : FlowDelay v z (n+m) (max (r-m) s) := by
  have hh := h.later (by omega : r≤m+max (r-m) s)
  have hg := g.later (by omega : s≤max (r-m) s)
  unfold FlowDelay
  rw [add_assoc,hh.1,hh.2]
  exact hg

theorem flow_pending_up {s v u p r : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hp : 3^(s-1)*u=p) (hr : FirstEven (3^s*u) r)
    (he : F r (3^s*u)%4=2) : FlowDelay v p (2*s) (r+2) := by
  have ha : 3^s*u=3*p := by
    rw [←hp,←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤s)]
  have ho : p%2=1 := by rw [←hp,Nat.mul_mod,hu,Nat.pow_mod];norm_num
  have hl : F 1 (3*p+1)=F 1 p := by
    change T (3*p+1)=T p
    unfold T
    split_ifs <;> omega
  have hg := (stack_fork hr).resolve_left (by intro e;have := e.1;omega)
  obtain ⟨h₁,h₂⟩ := flow_first hs hv hu (by omega : 0<r+2)
  unfold FlowDelay
  rw [h₁,h₂,←hg.2,ha,show 3*(3*p)+2=9*p+2 by omega]
  refine ⟨rfl,?_⟩
  rw [show r+2=1+(r+1) by omega,addF 1,addF 1,hl]

theorem flow_pending_down {s v u b r : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hp : 3^(s-1)*u=4*b+1) (hb : b%2=1)
    (hr : FirstEven (3^s*u) r) (he : F r (3^s*u)%4=0) :
    FlowDelay v b (2*s+2) r := by
  have ha : 3^s*u=3*(4*b+1) := by
    rw [←hp,←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤s)]
  have hi : 0<r := by
    by_contra! h
    have hg := hr.1
    rw [show r=0 by omega] at hg
    change 3^s*u%2=0 at hg
    omega
  have ht : F 1 (3^s*u/2)=9*b+2 := by
    change T (3^s*u/2)=9*b+2
    unfold T
    split_ifs <;> omega
  have hl : F 3 (3^s*u+1)=F 1 b := by
    change T (T (T (3^s*u+1)))=T b
    unfold T
    split_ifs <;> omega
  have hf := (first_fork (by omega : 1<3^s*u) (by omega) hr).2
  obtain ⟨_,hf⟩ := hf.resolve_right (by intro e;have := e.1;omega)
  obtain ⟨h₁,h₂⟩ := flow_first hs hv hu (by omega : 0<r+2)
  unfold FlowDelay
  rw [show 2*s+2+r=2*s+(r+2) by omega,h₁,h₂,←hf,add_comm r 1,addF 1 r,ht]
  refine ⟨rfl,?_⟩
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show 1+q+2=3+q by omega,addF 3 q,hl,addF 1 q]

theorem flow_pending_charge {s v u p : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hp : 3^(s-1)*u=p) {w : ℕ} (hw : 0<w) (hl : w≤p) :
    FlowCharge v w 1 (s-1) 0 ∧ 12*w<v := by
  have hh : 4*4^(s-1)*p<3^(s-1)*v := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤s),←hp,hv,mul_add,mul_one,
      mul_left_comm (3^(s-1)) (4^s)]
    have : 0<3^(s-1) := by positivity
    omega
  have hg : 4*4^(s-1)*w<3^(s-1)*v :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) hh
  refine ⟨⟨hw,by simpa using hg.le⟩,?_⟩
  have he : 12*3^(s-1)≤4*4^(s-1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 4≤s-1)
    rw [hk,pow_add,pow_add,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) k)
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(s-1))
  rw [←mul_assoc,mul_comm (3^(s-1)) 12]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ he) hg

end
end Coverage.GcdAttack.Trio

