import Coverage.ScoreBound
namespace Coverage.Ray
open Collatz InverseBudget InverseOpt FirstMerge Finset
open Pay

def Seen (x t : ℕ) (p : ℕ × ℚ) :=
  ∃ s : ℕ, F s p.1 = F t x ∧ p.2*speed t x = speed s p.1

theorem seen_later {x t v : ℕ} {p : ℕ × ℚ} (h : Seen x t p) (hl : t≤v) : Seen x v p := by
  obtain ⟨s,h1,h2⟩ := h
  have he := extend h1 h2 (v-t)
  rw [Nat.add_sub_of_le hl] at he
  exact ⟨_,he⟩

theorem simultaneous {x : ℕ} (S : Finset (ℕ × ℚ)) (hs : ∀ p ∈ S, Rel x p.1 p.2) :
    ∃ L, ∀ t ≥ L, ∀ p ∈ S, Seen x t p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p S _ ih =>
    obtain ⟨L,hL⟩ := ih (fun p hp => hs _ (mem_insert_of_mem hp))
    obtain ⟨t,h⟩ := hs p (mem_insert_self _ _)
    refine ⟨max L t,?_⟩
    intro u hu q hq
    rcases mem_insert.mp hq with rfl|h'
    · exact seen_later (t:=t) h ((le_max_right _ _).trans hu)
    exact hL u ((le_max_left _ _).trans hu) q h'

theorem finite_score_of (u : type_of% @relative) (R : type_of% @Pay.ratio)
    (C : type_of% @low_check) :
    ∀ {x : ℕ} {c : ℚ}, 0<x → Fresh x → 0<c →
      ∃ (S : Finset (ℕ × ℚ)) (L : ℕ), (∀ p, p ∈ S ↔ Above x c p) ∧
        (∀ t ≥ L, ∀ p ∈ S, Seen x t p) ∧ (∀ p ∈ S, 100*p.2*p.1 < 191*x) := by
  intro x c hp hx hc
  obtain ⟨S,hS⟩ := score_set u R C hp hx hc
  have hs := fun p (h : p∈S) => ((hS p).mp h).2
  obtain ⟨L,hL⟩ := simultaneous S hs
  exact ⟨S,L,hS,hL,fun p h => score_bound R C hp hx (hs p h)⟩

/-- The entire future spectrum above any positive cutoff is attained at
    a single finite time and at every subsequent time. -/
theorem finite_score {x : ℕ} {c : ℚ} (hp : 0<x) (hx : Fresh x) (hc : 0<c) :
    ∃ (S : Finset (ℕ × ℚ)) (L : ℕ), (∀ p, p ∈ S ↔ Above x c p) ∧
      (∀ t ≥ L, ∀ p ∈ S, Seen x t p) ∧ (∀ p ∈ S, 100*p.2*p.1 < 191*x) :=
  finite_score_of relative Pay.ratio low_check hp hx hc
end Coverage.Ray
