import Coverage.TrioPeakPaid

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- Any fixed low-origin path to the gate either merges for real or exhibits two even steps. -/
theorem peak_route_of (Arg0 : type_of% @peak_drop) {x t : ℕ} (hx : 5<x) (h : PeakPath .low x t .gate) :
    (∃ a s, 0<a ∧ a<x ∧ (a=x-5 ∨ a=x-2) ∧ t<s ∧ F s x=F s a) ∨
    (F t x%2=0 ∧ F (t+1) x%2=0) := by
  by_cases h₄ : F t x%4=0
  · right
    rw [addF t 1]
    change F t x%2=0 ∧ T (F t x)%2=0
    unfold T
    split_ifs <;> omega
  have hy : 5≤F t x := by
    cases h with
    | next _ row u he =>
      rw [addF]
      exact (row.lift u he).1
  exact Or.inl (Arg0 hx h (by omega) h₄)

theorem peak_route {x t : ℕ} (hx : 5<x) (h : PeakPath .low x t .gate) :
    (∃ a s, 0<a ∧ a<x ∧ (a=x-5 ∨ a=x-2) ∧ t<s ∧ F s x=F s a) ∨
    (F t x%2=0 ∧ F (t+1) x%2=0) :=
  peak_route_of peak_drop hx h

/-- The same bound holds over all borrowed paths, including arbitrary rises. -/
theorem peak_stop_of (Arg0 : type_of% @peak_horizon) (Arg1 : type_of% @peak_gate_forbidden) {x : ℕ} (hx : LeastBad x) :
    ∃ L, ∀ {t p}, PeakPath .low x t p → t<L ∧ (p=.gate → F t x%4=0) := by
  have hb := peak_bad hx.1
  have h₀ : PeakPort.low.view x (F 0 (x-5)) (F 0 (x-2)) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨L,hL⟩ := Arg0 hx hx.1 (by omega) (by omega) h₀
  refine ⟨L,?_⟩
  intro t p h
  refine ⟨hL h,?_⟩
  rintro rfl
  exact Arg1 hx hx.1 (by omega) (by omega) h₀ h

theorem peak_stop {x : ℕ} (hx : LeastBad x) :
    ∃ L, ∀ {t p}, PeakPath .low x t p → t<L ∧ (p=.gate → F t x%4=0) :=
  peak_stop_of peak_horizon peak_gate_forbidden hx

/-- The upper budget pays both options at every admissible late entrance. -/
theorem peak_external_stop_of (Arg0 : type_of% @peak_late_horizon) (Arg1 : type_of% @peak_avoid) {x n k u : ℕ} (hx : LeastBad x) (hb : Bad n)
    (hn : n+5=3^k*u) (hc : 2^(k+3)*u≤x) :
    ∃ L, ∀ {t p}, PeakPath .high n t p → t<L ∧ (p=.gate → F t n%4=0) := by
  have h₂ : 2^(k+2)*u≤x :=
    le_trans (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show k+2≤k+3 by omega))) hc
  obtain ⟨L,hL⟩ := Arg0 hx hb hn h₂
  refine ⟨L,?_⟩
  intro t p h
  refine ⟨hL h,?_⟩
  rintro rfl
  exact Arg1 hx hb hn hc h

theorem peak_external_stop {x n k u : ℕ} (hx : LeastBad x) (hb : Bad n)
    (hn : n+5=3^k*u) (hc : 2^(k+3)*u≤x) :
    ∃ L, ∀ {t p}, PeakPath .high n t p → t<L ∧ (p=.gate → F t n%4=0) :=
  peak_external_stop_of peak_late_horizon peak_avoid hx hb hn hc

end
end Coverage.GcdAttack.Trio

