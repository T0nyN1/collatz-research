import Coverage.TrioPeakRise

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- Each row is read at the actual value of the same fixed start n. -/
inductive PeakPath (p : PeakPort) (n : ℕ) : ℕ → PeakPort → Prop
  | empty : PeakPath p n 0 p
  | next {t L c : ℕ} {q r : PeakPort} :
      PeakPath p n t q → PeakRow q r L c → (u : ℕ) →
        F t n=c+2^L*u → PeakPath p n (t+L) r
  | rise {t k u v : ℕ} :
      PeakPath p n t .low → F t n+1=2^(k+4)*u →
        3^(k+1)*u=680830863939771970553+2^72*v → PeakPath p n (t+(k+76)) .high

theorem PeakPath.view {p q : PeakPort} {t n a b : ℕ} (h : PeakPath p n t q)
    (h₀ : p.view n a b) : q.view (F t n) (F t a) (F t b) := by
  induction h with
  | empty => exact h₀
  | next _ row u he ih =>
    rw [addF,addF,addF]
    exact (row.step u he ih).2
  | @rise t k _ _ _ he hc ih =>
    rw [addF t (k+76),addF t (k+76),addF t (k+76)]
    exact peak_boost he hc ih

/-- Both options from the first fork now cost the same number of short steps. -/
theorem peak_gate_odd_of (Arg0 : type_of% @first_fork) {y : ℕ} (hy : 1<y) (ho : y%2=1) :
    ∃ s, 0<s ∧ (F s y=F s (PeakPort.gate.left y) ∨ F s y=F s (PeakPort.gate.right y)) := by
  obtain ⟨r,hr⟩ := first_even y
  refine ⟨r+2,by omega,?_⟩
  rcases (Arg0 hy ho hr).2 with ⟨_,he⟩|⟨_,he⟩
  · right
    have ht : F 1 (PeakPort.gate.right y)=y/2 := by
      change T (y-1)=y/2
      unfold T
      split_ifs <;> omega
    rw [←he,show r+2=1+(r+1) by omega,addF 1,ht]
  · left
    have ht : F 1 (2*y+1)=PeakPort.gate.left y := by
      change T (2*y+1)=3*y+2
      unfold T
      split_ifs <;> omega
    rw [show r+3=1+(r+2) by omega,addF 1,ht] at he
    exact he.symm

theorem peak_gate_odd {y : ℕ} (hy : 1<y) (ho : y%2=1) :
    ∃ s, 0<s ∧ (F s y=F s (PeakPort.gate.left y) ∨ F s y=F s (PeakPort.gate.right y)) :=
  peak_gate_odd_of first_fork hy ho

theorem peak_gate_of (Arg0 : type_of% @peak_gate_odd) {y : ℕ} (hy : 1<y) (ho : y%4≠0) :
    ∃ s, 0<s ∧ (F s y=F s (PeakPort.gate.left y) ∨ F s y=F s (PeakPort.gate.right y)) := by
  rcases Nat.mod_two_eq_zero_or_one y with h|h
  · refine ⟨2,by decide,Or.inl ?_⟩
    change T (T y)=T (T (3*y+2))
    unfold T
    split_ifs <;> omega
  exact Arg0 hy h

theorem peak_gate {y : ℕ} (hy : 1<y) (ho : y%4≠0) :
    ∃ s, 0<s ∧ (F s y=F s (PeakPort.gate.left y) ∨ F s y=F s (PeakPort.gate.right y)) :=
  peak_gate_of peak_gate_odd hy ho

/-- The entering arms can be reached at two unrelated times. -/
theorem peak_gate_merge_of (Arg0 : type_of% @peak_gate) {p : PeakPort} {n t a b j k : ℕ}
    (h₀ : p.view n (F j a) (F k b)) (h : PeakPath p n t .gate)
    (hy : 1<F t n) (ho : F t n%4≠0) :
    ∃ s, t<s ∧ (F s n=F (j+s) a ∨ F s n=F (k+s) b) := by
  obtain ⟨r,hr,hd⟩ := Arg0 hy ho
  refine ⟨t+r,by omega,?_⟩
  rw [addF t r,addF j (t+r),addF k (t+r),addF t r,addF t r]
  rcases h.view h₀ with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> tauto

theorem peak_gate_merge {p : PeakPort} {n t a b j k : ℕ}
    (h₀ : p.view n (F j a) (F k b)) (h : PeakPath p n t .gate)
    (hy : 1<F t n) (ho : F t n%4≠0) :
    ∃ s, t<s ∧ (F s n=F (j+s) a ∨ F s n=F (k+s) b) :=
  peak_gate_merge_of peak_gate h₀ h hy ho

/-- Actual lower sources for every finite path to a gate outside the multiples of four. -/
theorem peak_drop_of (Arg0 : type_of% @peak_gate_merge) {x t : ℕ} (hx : 5<x) (h : PeakPath .low x t .gate)
    (hy : 1<F t x) (ho : F t x%4≠0) :
    ∃ a s, 0<a ∧ a<x ∧ (a=x-5 ∨ a=x-2) ∧ t<s ∧ F s x=F s a := by
  have h₀ : PeakPort.low.view x (F 0 (x-5)) (F 0 (x-2)) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨s,hs,hm⟩ := Arg0 h₀ h hy ho
  simp only [zero_add] at hm
  rcases hm with ha|ha
  · exact ⟨x-5,s,by omega,by omega,Or.inl rfl,hs,ha⟩
  · exact ⟨x-2,s,by omega,by omega,Or.inr rfl,hs,ha⟩

theorem peak_drop {x t : ℕ} (hx : 5<x) (h : PeakPath .low x t .gate)
    (hy : 1<F t x) (ho : F t x%4≠0) :
    ∃ a s, 0<a ∧ a<x ∧ (a=x-5 ∨ a=x-2) ∧ t<s ∧ F s x=F s a :=
  peak_drop_of peak_gate_merge hx h hy ho

theorem peak_bad {n : ℕ} (hn : Bad n) : 8≤n := by
  have ht := bad_large hn
  by_contra! he
  have hc : n=5 ∨ n=6 ∨ n=7 := by omega
  rcases hc with rfl|rfl|rfl
  · exact hn.2 4 (by decide)
  · exact hn.2 6 (by decide)
  · exact hn.2 11 (by decide)

theorem peak_gate_forbidden_of (Arg0 : type_of% @peak_gate_merge) {x n t a b j k : ℕ} {p : PeakPort} (hx : LeastBad x) (hn : Bad n)
    (ha' : a<x) (hb' : b<x)
    (h₀ : p.view n (F j a) (F k b)) (h : PeakPath p n t .gate) :
    F t n%4=0 := by
  have hy : 8≤F t n := peak_bad (hn.along t)
  by_contra! he
  obtain ⟨s,_,hm⟩ := Arg0 h₀ h (by omega) (by omega)
  have hc : Bad (F s n) := hn.along s
  rcases hm with he|he
  · rw [he] at hc
    exact ha'.not_ge (hx.2 a (Pay.bad_back (t:=_) hc))
  · rw [he] at hc
    exact hb'.not_ge (hx.2 b (Pay.bad_back (t:=_) hc))

theorem peak_gate_forbidden {x n t a b j k : ℕ} {p : PeakPort} (hx : LeastBad x) (hn : Bad n)
    (ha' : a<x) (hb' : b<x)
    (h₀ : p.view n (F j a) (F k b)) (h : PeakPath p n t .gate) :
    F t n%4=0 :=
  peak_gate_forbidden_of peak_gate_merge hx hn ha' hb' h₀ h

/-- Only one of the two entering arms is needed to bound all path lengths. -/
theorem peak_horizon {x n t₀ a b : ℕ} {p : PeakPort} (hx : LeastBad x) (hn : Bad n)
    (ha : 0<a) (ha' : a<x) (h₀ : p.view n (F t₀ a) b) :
    ∃ L, ∀ {t q}, PeakPath p n t q → t<L := by
  have h₁ : ∃ L, F L a=1 := by
    by_contra! he
    exact ha'.not_ge (hx.2 a ⟨ha,he⟩)
  obtain ⟨L,hL⟩ := h₁
  refine ⟨L,?_⟩
  intro t q h
  by_contra! hh
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show L≤t₀+t by omega)
  have hs : F t (F t₀ a)≤2 := by
    rw [←addF,hu,addF,hL]
    have he : F u 1=1 ∨ F u 1=2 := Coverage.one_small u
    omega
  have hy : 8≤F t n := peak_bad (hn.along t)
  rcases h.view h₀ with ⟨he,_⟩|⟨he,_⟩ <;> rw [he] at hs <;>
    cases q <;> simp only [PeakPort.left,PeakPort.right] at hs <;> omega

end
end Coverage.GcdAttack.Trio

