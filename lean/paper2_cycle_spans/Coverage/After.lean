import Collatz.Basic.Defs
import Coverage.MarkEscape
import Coverage.RayRoot
import Coverage.Relative
import Coverage.Shift
import FirstMerge.Branch
import FirstMerge.Loop
import FirstMerge.Score
import InverseBudget
import InverseOpt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- T289 (audit copy): import block pruned; removed: Coverage.MarkBudget
namespace Coverage.Mark
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Ray Pay Real
noncomputable section

def Later (x a : ℕ) := ∃ t s, F t x=F s a ∧ odds s a≤odds t x

variable {x a b : ℕ}

theorem later_tail (x u : ℕ) : Later x (F u x) := ⟨u,0,rfl,by simp [odds]⟩
theorem later_refl (x : ℕ) : Later x x := ⟨0,0,rfl,le_rfl⟩

theorem Later.fresh (h : Later x a) (hx : Fresh x) : Fresh a := by
  obtain ⟨t,s,he,_⟩ := h
  exact (rel_of_meet he.symm).fresh hx

theorem Later.trans (h : Later x a) (g : Later a b) : Later x b := by
  obtain ⟨t,s,he,ho⟩ := h
  obtain ⟨u,v,hf,hp⟩ := g
  refine ⟨t+u,v+s,(follow he u).trans ((show F (s+u) a=F (u+s) a by
    rw [Nat.add_comm]).trans (follow hf s)),?_⟩
  have h1 : odds (s+u) a=odds (u+s) a := by rw [Nat.add_comm]
  rw [odds_join,odds_join u] at h1
  change orbit T t x = orbit T s a at he
  change orbit T u a = orbit T v b at hf
  rw [odds_join,odds_join t,he,←hf]
  omega

theorem many_odd (hp : 0<x) (n : ℕ) : ∃ t, n≤odds t x := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨i,hi⟩ := some_odd (F t x) (posF hp t)
    refine ⟨t+(i+1),?_⟩
    rw [odds_join,odds]
    change orbit T i (orbit T t x)%2=1 at hi
    rw [hi];omega

theorem after (hp : 0<x) (hx : Fresh x) (B : ℕ) :
    ∃ u, ∀ a, Later (F u x) a → B≤a := by
  obtain ⟨b,hb⟩ := limit_set hx B
  obtain ⟨u,hu⟩ := many_odd hp (b.toNat+1)
  refine ⟨u,?_⟩
  rintro a ⟨t,s,he,ho⟩
  by_contra! hl
  have h0 := (hb a hl (u+t) s (by rw [addF,he])).1
  rw [odds_join] at h0
  unfold F at ho
  omega


end
end Coverage.Mark
