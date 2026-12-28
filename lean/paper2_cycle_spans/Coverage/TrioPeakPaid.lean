import Coverage.TrioPeakTable
import Coverage.NegFiveRun

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem peak_source {n k u : ℕ} (hn : n+5=3^k*u) :
    ∃ a b, 0<a ∧ a<b ∧ a+1=2^(k+2)*u ∧ b+1=2^(k+3)*u ∧
      PeakPort.high.view n (F (k+2) a) (F (k+3) b) := by
  have hu : 0<u := by
    by_contra! he
    rw [show u=0 by omega,mul_zero] at hn
    omega
  have hp : 0<2^k*u := by positivity
  let a := 2^(k+2)*u-1
  let b := 2^(k+3)*u-1
  have h : 0<a ∧ a<b ∧ a+1=2^(k+2)*u ∧ b+1=2^(k+3)*u := by
    unfold a b
    rw [pow_add,pow_add,show (2:ℕ)^k*2^2*u=4*(2^k*u) by ring,
        show (2:ℕ)^k*2^3*u=8*(2^k*u) by ring]
    omega
  obtain ⟨ha,hb,he,hf⟩ := h
  refine ⟨a,b,ha,hb,he,hf,Or.inl ?_⟩
  have he' := (Guard.climb he).1
  have hf' := (Guard.climb hf).1
  rw [pow_add,show (3:ℕ)^k*3^2*u=9*(3^k*u) by ring,←hn] at he'
  rw [pow_add,show (3:ℕ)^k*3^3*u=27*(3^k*u) by ring,←hn] at hf'
  change F (k+2) a=9*n+44 ∧ F (k+3) b=27*n+134
  omega

theorem peak_gate_height {n t : ℕ} (h : PeakPath .high n t .gate) : 5≤F t n := by
  cases h with
  | next _ row u he =>
    rw [addF]
    exact (row.lift u he).1

/-- At a paid high entrance the two available clocks differ by one. -/
theorem peak_paid_of (Arg0 : type_of% @peak_source) (Arg1 : type_of% @peak_gate_merge) {n t k u : ℕ} (hn : n+5=3^k*u) (h : PeakPath .high n t .gate)
    (ho : F t n%4≠0) :
    ∃ a j s, 0<a ∧ (j=k+2 ∨ j=k+3) ∧ a+1=2^j*u ∧ t<s ∧ F s n=F (j+s) a := by
  obtain ⟨a,b,ha,hb,he,hf,h₀⟩ := Arg0 hn
  have hy := peak_gate_height h
  obtain ⟨s,hs,hm⟩ := Arg1 h₀ h (by omega) ho
  rcases hm with hm|hm
  · exact ⟨a,k+2,s,ha,Or.inl rfl,he,hs,hm⟩
  · exact ⟨b,k+3,s,by omega,Or.inr rfl,hf,hs,hm⟩

theorem peak_paid {n t k u : ℕ} (hn : n+5=3^k*u) (h : PeakPath .high n t .gate)
    (ho : F t n%4≠0) :
    ∃ a j s, 0<a ∧ (j=k+2 ∨ j=k+3) ∧ a+1=2^j*u ∧ t<s ∧ F s n=F (j+s) a :=
  peak_paid_of peak_source peak_gate_merge hn h ho

theorem peak_late_of (Arg0 : type_of% @peak_paid) {x i t k u : ℕ} (hn : F i x+5=3^k*u) (hc : 2^(k+3)*u≤x)
    (h : PeakPath .high (F i x) t .gate) (ho : F (i+t) x%4≠0) :
    ∃ a j s, 0<a ∧ a<x ∧ (j=k+2 ∨ j=k+3) ∧ a+1=2^j*u ∧ t<s ∧
      F (i+s) x=F (j+s) a := by
  rw [addF] at ho
  obtain ⟨a,j,s,ha,hj,he,hs,hm⟩ := Arg0 hn h ho
  have hc' := Nat.mul_le_mul_right u
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show j≤k+3 by omega))
  exact ⟨a,j,s,ha,by omega,hj,he,hs,by rw [addF,hm]⟩

theorem peak_late {x i t k u : ℕ} (hn : F i x+5=3^k*u) (hc : 2^(k+3)*u≤x)
    (h : PeakPath .high (F i x) t .gate) (ho : F (i+t) x%4≠0) :
    ∃ a j s, 0<a ∧ a<x ∧ (j=k+2 ∨ j=k+3) ∧ a+1=2^j*u ∧ t<s ∧
      F (i+s) x=F (j+s) a :=
  peak_late_of peak_paid hn hc h ho

theorem peak_avoid_of (Arg0 : type_of% @peak_source) (Arg1 : type_of% @peak_gate_forbidden) {x n t k u : ℕ} (hx : LeastBad x) (hb : Bad n)
    (hn : n+5=3^k*u) (hc : 2^(k+3)*u≤x) (h : PeakPath .high n t .gate) :
    F t n%4=0 := by
  obtain ⟨a,b,_,hab,_,he,h₀⟩ := Arg0 hn
  exact Arg1 hx hb (by omega) (by omega) h₀ h

theorem peak_avoid {x n t k u : ℕ} (hx : LeastBad x) (hb : Bad n)
    (hn : n+5=3^k*u) (hc : 2^(k+3)*u≤x) (h : PeakPath .high n t .gate) :
    F t n%4=0 :=
  peak_avoid_of peak_source peak_gate_forbidden hx hb hn hc h

theorem peak_late_horizon_of (Arg0 : type_of% @peak_source) (Arg1 : type_of% @peak_horizon) {x n k u : ℕ} (hx : LeastBad x) (hb : Bad n)
    (hn : n+5=3^k*u) (hc : 2^(k+2)*u≤x) : ∃ L, ∀ {t q}, PeakPath .high n t q → t<L := by
  obtain ⟨a,b,ha,_,he,_,h₀⟩ := Arg0 hn
  exact Arg1 hx hb ha (by omega) h₀

theorem peak_late_horizon {x n k u : ℕ} (hx : LeastBad x) (hb : Bad n)
    (hn : n+5=3^k*u) (hc : 2^(k+2)*u≤x) : ∃ L, ∀ {t q}, PeakPath .high n t q → t<L :=
  peak_late_horizon_of peak_source peak_horizon hx hb hn hc

/-- A long run of 110 pays for both sources even at a large current height. -/
theorem peak_stretch_of (Arg0 : type_of% @neg_five_run) {x n j u : ℕ} (hn : n+5=8^(j+3)*u) (hc : n+5≤2^j*x) :
    F (3*(j+3)) n+5=3^(2*(j+3))*u ∧ 2^(2*(j+3)+3)*u≤x := by
  constructor
  · rw [Arg0 hn,pow_mul]
    rfl
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2:ℕ)^j)
    rw [←mul_assoc,←pow_add,show j+(2*(j+3)+3)=3*(j+3) by omega,pow_mul]
    rw [hn] at hc
    exact hc

theorem peak_stretch {x n j u : ℕ} (hn : n+5=8^(j+3)*u) (hc : n+5≤2^j*x) :
    F (3*(j+3)) n+5=3^(2*(j+3))*u ∧ 2^(2*(j+3)+3)*u≤x :=
  peak_stretch_of neg_five_run hn hc

end
end Coverage.GcdAttack.Trio

