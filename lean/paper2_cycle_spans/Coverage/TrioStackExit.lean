import Coverage.TrioStackGate

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem RollTower.odd_gate {x w k d n u t : ℕ} (ht : RollTower x w k d)
    (hx : LeastBad x) (hw : w=2*4^(n+2)*u) (hu : u%2=1) (hb : 3^n*u=128*t+79) :
    RollHit x (27*(128*t+79)) ∧ ¬RollHit (27*(128*t+79)) (128*t+79) := by
  have he : w=2*4^(1+(n+1))*u := by rwa [show 1+(n+1)=n+2 by omega]
  have hh := stack_code_three.odd ht hx he hu (show n+1+0=n+1 by omega)
  have hg := ht.high_odd he hu
  have ht' : 3^(1+(n+1)+1)*u=27*(128*t+79) := by
    rw [show 1+(n+1)+1=3+n by omega,pow_add,mul_assoc,hb]
    rfl
  rw [ht'] at hg hh
  rw [hb] at hh
  exact ⟨hg,hh⟩

theorem RollTower.even_gate {x m w k d n u t : ℕ} (ht : RollTower x w k d)
    (hx : LeastBad x) (ha : RollBase x m) (hm : 2^k*d≤3*m+1)
    (hw : w=4^(n+2)*u) (hu : 0<u) (hb : 3^(n+1)*u=512*t+297) :
    RollHit x (27*(512*t+297)+2) ∧ ¬RollHit (27*(512*t+297)+2) (512*t+297+2) := by
  have he : w=2*4^(1+n)*(2*u) := by
    rw [hw,show n+2=1+n+1 by omega,pow_succ']
    ring
  have hh := stack_code_three.even ht hx ha hm he hu
  have hg : RollHit x (9*(3^(n+2)*u)+2) := by
    apply ht.active.trans
    rw [hw]
    exact ⟨2*(n+2),0,roll_scale_four _ _⟩
  have ht' : 3^(1+n+3)*u=27*(512*t+297) := by
    rw [show 1+n+3=3+(n+1) by omega,pow_add 3 3,mul_assoc,hb]
    rfl
  rw [ht',show n+0+1=n+1 by omega,hb] at hh
  rw [pow_succ' 3 (n+1),mul_assoc,hb] at hg
  rw [show 9*(3*(512*t+297))=27*(512*t+297) by ring] at hg
  exact ⟨hg,hh⟩

theorem RollBase.stack_odd_exit_of (Arg0 : type_of% @RollTower.odd_gate) {x m w k d n u t r : ℕ} (h : RollBase x m)
    (ht : RollTower x w k d) (hx : LeastBad x)
    (hw : w=2*4^(n+2)*u) (hu : u%2=1) (hb : 3^n*u=128*t+79)
    (hr : FirstEven (81*t+50) r) :
    64*x+21≤27*(128*t+79) ∧ F r (81*t+50)%4=0 ∧
      6*x+2≤F r (81*t+50) ∧ (0<r → 36*m+8≤F r (81*t+50)) := by
  obtain ⟨hy,hn⟩ := (Arg0 ht) hx hw hu hb
  have hf := stack_bare_trace t
  refine ⟨?_,h.stack_force hx hy hn hf (by omega) hr⟩
  have hit : RollHit x (54*t+33) := by
    apply hy.trans
    refine ⟨7,1,?_⟩
    rw [hf.1]
    change 81*t+50=T (54*t+33)
    unfold T
    split_ifs <;> omega
  have := hx.2 _ (hit.bad hx.1)
  omega

theorem RollBase.stack_odd_exit {x m w k d n u t r : ℕ} (h : RollBase x m)
    (ht : RollTower x w k d) (hx : LeastBad x)
    (hw : w=2*4^(n+2)*u) (hu : u%2=1) (hb : 3^n*u=128*t+79)
    (hr : FirstEven (81*t+50) r) :
    64*x+21≤27*(128*t+79) ∧ F r (81*t+50)%4=0 ∧
      6*x+2≤F r (81*t+50) ∧ (0<r → 36*m+8≤F r (81*t+50)) :=
  RollBase.stack_odd_exit_of RollTower.odd_gate h ht hx hw hu hb hr

theorem RollBase.stack_even_exit_of (Arg0 : type_of% @RollTower.even_gate) {x m w k d n u t r : ℕ} (h : RollBase x m)
    (ht : RollTower x w k d) (hx : LeastBad x) (hm : 2^k*d≤3*m+1)
    (hw : w=4^(n+2)*u) (hu : 0<u) (hb : 3^(n+1)*u=512*t+297)
    (hr : FirstEven (81*t+47) r) :
    256*(6*m+1)+85≤27*(512*t+297)+2 ∧ F r (81*t+47)%4=0 ∧
      6*x+2≤F r (81*t+47) ∧ (0<r → 36*m+8≤F r (81*t+47)) := by
  obtain ⟨hy,hn⟩ := (Arg0 ht) hx h hm hw hu hb
  have hf := stack_offset_trace t
  refine ⟨?_,h.stack_force hx hy hn hf (by omega) hr⟩
  have hit : RollHit x (9*(9*t+5)+2) := by
    apply hy.trans
    refine ⟨9,0,?_⟩
    rw [hf.1]
    change 81*t+47=9*(9*t+5)+2
    omega
  have := h.least _ hit
  omega

theorem RollBase.stack_even_exit {x m w k d n u t r : ℕ} (h : RollBase x m)
    (ht : RollTower x w k d) (hx : LeastBad x) (hm : 2^k*d≤3*m+1)
    (hw : w=4^(n+2)*u) (hu : 0<u) (hb : 3^(n+1)*u=512*t+297)
    (hr : FirstEven (81*t+47) r) :
    256*(6*m+1)+85≤27*(512*t+297)+2 ∧ F r (81*t+47)%4=0 ∧
      6*x+2≤F r (81*t+47) ∧ (0<r → 36*m+8≤F r (81*t+47)) :=
  RollBase.stack_even_exit_of RollTower.even_gate h ht hx hm hw hu hb hr

end
end Coverage.GcdAttack.Trio

