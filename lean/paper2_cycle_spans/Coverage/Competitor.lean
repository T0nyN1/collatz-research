import Coverage.EntryClock
namespace Coverage.Guard
open Collatz InverseBudget InverseOpt FirstMerge Finset

def Rival (L J q : ℕ) := ∃ a < cap L J, ∃ t : ℕ,
  F t a=finish L q ∧ ¬(a=start L q ∧ t=L)

theorem smaller_cap (L J : ℕ) : cap L J ≤ 21*3^L*3^J := by
  rw [cap,amp,←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))

theorem short_route (T0 : type_of% @trace_odd) {L J q a t : ℕ} (hL : 0<L) (hq : span J q)
    (hm : 3∣start L q) (ha : a<cap L J) (ht : t≤J)
    (he : F t a=finish L q) (hn : ¬(a=start L q ∧ t=L)) : Via L J J q := by
  obtain ⟨i,j,hij,ho,hk⟩ := last_odd hL (need_odds hL hq ha he)
  have hf : F j (F i a)+1=3^L*q := by
    rw [←addF,hij,he,finish_eq L (span_pos hq)]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show L≤j by
    rw [←hk];exact odds_time _ _)
  obtain ⟨u,hh,hu,hl,hs,hp⟩ := T0 hf hk hd ho hL
  by_cases h : d=0
  · rw [h,pow_zero] at hh hs
    have hx : F i a = start L q := by
      have := start_eq L (span_pos hq)
      omega
    obtain ⟨ha',hi⟩ := no_indirect hL hq hm ha hx
    exact (hn ⟨ha',by omega⟩).elim
  exact ⟨d,by omega,by omega,u,hp (by omega),hs,hu,hq,a,ha,i,by omega,hh⟩

theorem competitor_of (T0 : type_of% @trace_odd) :
    ∀ {L b q : ℕ}, 0<L → span (5*b) q → 3∣start L q → Rival L (5*b) q →
      Via L (5*b) (5*b) q ∨ Late L b (finish L q) := by
  classical
  intro L b q hL hq hm h
  unfold Rival at h
  let a := Nat.find h
  obtain ⟨ha,t,he,hn⟩ := Nat.find_spec h
  change a<cap L (5*b) at ha
  change F t a=finish L q at he
  change ¬(a=start L q ∧ t=L) at hn
  by_cases ht : t≤5*b
  · exact Or.inl (short_route T0 hL hq hm ha ht he hn)
  right
  refine ⟨a,ha.trans_le (smaller_cap _ _),?_,t,he⟩
  by_contra! hf
  have hlt := hf.trans ha
  have hs : F (t-5*b) (F (5*b) a)=finish L q := by
    rw [←addF,Nat.add_sub_of_le (by omega),he]
  have hs' : ¬(F (5*b) a=start L q ∧ t-5*b=L) := by
    rintro ⟨hx,hk⟩
    obtain ⟨ha',hi⟩ := no_indirect hL hq hm ha hx
    exact hn ⟨ha',by omega⟩
  exact Nat.find_min h hf ⟨hlt,_,hs,hs'⟩

theorem competitor {L b q : ℕ} (hL : 0<L) (hq : span (5*b) q)
    (hm : 3∣start L q) (h : Rival L (5*b) q) :
    Via L (5*b) (5*b) q ∨ Late L b (finish L q) :=
  competitor_of trace_odd hL hq hm h
end Coverage.Guard
