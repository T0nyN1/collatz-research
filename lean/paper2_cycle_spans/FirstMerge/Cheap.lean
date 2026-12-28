import FirstMerge.Loop
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 512
namespace FirstMerge
open Collatz InverseOpt InverseBudget Finset

variable {x n i a e : ℕ} {I : Finset ℕ} {A E : ℕ → ℕ}

/-- The loss is allowed to reach 32^n. Both lengths and both odd counts
    are the actual ones. The test involves only natural numbers. -/
def Cheap (n x i a e : ℕ) : Prop :=
  3^(odds (i+1) x)*2^(e+1) ≤ 32^n*(2^(i+1)*3^(odds (e+1) a))

theorem cheap_iff : Cheap n x i a e ↔ 1≤(32:ℚ)^n*score x i a e := by
  unfold Cheap score
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  norm_cast

theorem small_source (p : 0<x) (inj : Fresh x)
    (r : Branch x i a e) (c : Cheap n x i a e) :
    a ≤ 32^n * (2^331*x) := by
  have po := r.positive p
  have h := (cheap_iff.mp c).trans (mul_le_mul_of_nonneg_left
    (r.estimate inj p) (by positivity : (0:ℚ)≤32^n))
  unfold scale cost at h
  rw [←mul_assoc,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

theorem frequency (h : Family x I A E) (p : 0<x) (inj : Fresh x)
    (cheap : ∀ i∈I, Cheap n x i (A i) (E i)) (d : ℕ) (big : 2^331*x<32^d) :
    I.card ≤ 438*30^(n+d) := by
  apply le_trans _ (absorb (n+d))
  apply h.count inj
  intro i hi
  rw [pow_add]
  exact (small_source p inj (h _ hi) (cheap i hi)).trans_lt
    (Nat.mul_lt_mul_of_pos_left big (by positivity))

/-- A fixed start, witnesses strictly beyond its binary length, arbitrary
    finite support. No single path has to beat the primary gain. -/
def Rich (x : ℕ) : Prop :=
  ∀ j : ℕ, ∃ n≥j, ∃ (I : Finset ℕ) (A E : ℕ → ℕ),
    31^n≤I.card ∧ Family x I A E ∧
      ∀ i ∈ I, x<2^(i+1) ∧ Cheap n x i (A i) (E i)

theorem Rich.repeat (h : Rich x) (p : 0<x) : ¬Fresh x := by
  intro inj
  let d := 2^331*x
  have big : 2^331*x<32^d := Nat.lt_pow_self (by decide)
  obtain ⟨m,gap⟩ := amplify (a:=31) (b:=30) (by decide) (by decide) (438*30^d)
  obtain ⟨n,lo,I,A,E,count,f,c⟩ := h m
  have cap := count.trans (frequency f p inj (fun i u => (c i u).2) d big)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  apply cap.not_gt
  calc
    _ = (438*30^d*30^m)*30^k := by rw [pow_add,pow_add]; ring
    _ < 31^m*31^k := Nat.mul_lt_mul_of_lt_of_le gap
      (Nat.pow_le_pow_left (by decide) _) (by positivity)
    _ = _ := (pow_add _ _ _).symm

theorem cheap_late (h : ¬Fresh x) (p : 0<x) (k : ℕ) :
    ∃ i>k, Branch x i (2*F (i+1) x) 0 ∧ 1≤score x i (2*F (i+1) x) 0 := by
  obtain ⟨i,r,t⟩ := periodic_gain p h (2^(k+1))
  have one : (1:ℚ)≤↑((2:ℕ)^(k+1)) := by exact_mod_cast Nat.one_le_pow (k+1) 2 (by decide)
  refine ⟨i,?_,r,one.trans t.le⟩
  by_contra! l
  have z : odds 1 (2*F (i+1) x)=0 := by simp [odds]
  unfold score at t
  rw [z,pow_zero,mul_one,pow_one,lt_div_iff₀ (by positivity)] at t
  have b : (2:ℚ)^(i+1) ≤ ↑((2:ℕ)^(k+1)) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤k+1 by omega)
  have pos : (1:ℚ)≤3^odds (i+1) x := one_le_pow₀ (by norm_num)
  exact t.not_ge (b.trans (le_mul_of_one_le_right (by positivity) (by linarith)))

theorem many_late (h : ¬Fresh x) (p : 0<x) (u : ℕ) :
    ∃ I : Finset ℕ, I.card=u ∧
    ∀ i∈I, x<2^(i+1) ∧ Branch x i (2*F (i+1) x) 0 ∧ 1≤score x i (2*F (i+1) x) 0 := by
  induction u with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ u ih =>
    obtain ⟨I,c,hI⟩ := ih
    obtain ⟨i,l,r,t⟩ := cheap_late h p (I.sup id + x)
    have ne : i ∉ I := by
      intro hi
      have e : i≤I.sup id := le_sup (f:=id) hi
      omega
    refine ⟨insert i I,by rw [card_insert_of_notMem ne,c],?_⟩
    intro j hj
    rcases mem_insert.mp hj with e|e
    · subst j
      exact ⟨lt_trans (by omega : x < i+1) (Nat.lt_two_pow_self),r,t⟩
    exact hI j e

theorem rich_iff (p : 0<x) : Rich x ↔ ¬Fresh x := by
  refine ⟨fun h => h.repeat p,?_⟩
  intro h j
  obtain ⟨I,c,l⟩ := many_late h p (31^j)
  refine ⟨j,le_rfl,I,fun i => 2*F (i+1) x,fun _ => 0,c.ge,fun i u => (l i u).2.1,?_⟩
  intro i u
  refine ⟨(l i u).1,cheap_iff.mpr ?_⟩
  have ge : (1:ℚ)≤32^j := one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le ge (l i u).2.2

#print axioms frequency
#print axioms Rich.repeat
#print axioms rich_iff
end FirstMerge
