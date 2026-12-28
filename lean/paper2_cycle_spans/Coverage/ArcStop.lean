import Coverage.ArcCycle
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

theorem arc_simple {x p : ℕ} (he : F p x=x) (hm : ∀ t, 0 < t → t < p → F t x ≠ x) :
    Pay.Simple p x := by
  have hneq : ∀ i j, i < j → j < p → F i x ≠ F j x := by
    intro i j hij hj h
    have ht := follow h (p-i)
    rw [show i+(p-i)=p by omega,he,show j+(p-i)=p+(j-i) by omega,addF,he] at ht
    exact hm _ (by omega) (by omega) ht.symm
  intro i hi j hj h
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (hneq i j h' (mem_range.mp hj) h).elim
  · exact h'
  exact (hneq j i h' (mem_range.mp hi) h.symm).elim

theorem arc_stop_of (C : type_of% @arc_cycle)
    {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (he : F p x=x)
    (hm : ∀ t, 0 < t → t < p → F t x ≠ x)
    (hq : odds p x ≤ 10^27) (ht : ¬ArcWidePair x p (odds p x) 16) :
    ∃ j, F j x=1 := by
  by_contra! hn
  have l : ArcLoop x p (odds p x) := ⟨⟨hx,hn⟩,hp,he,rfl,arc_simple he hm⟩
  exact hq.not_gt (C l ht).1

theorem arc_stop {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (he : F p x=x)
    (hm : ∀ t, 0 < t → t < p → F t x ≠ x)
    (hq : odds p x ≤ 10^27) (ht : ¬ArcWidePair x p (odds p x) 16) :
    ∃ j, F j x=1 :=
  arc_stop_of arc_cycle hx hp he hm hq ht
end
end Coverage.Direct
