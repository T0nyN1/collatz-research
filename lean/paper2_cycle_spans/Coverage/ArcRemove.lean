import Coverage.ValeSeparation
import Coverage.ArcStop
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem arc_remove_of (C : type_of% @arc_cycle) (T0 : type_of% @arc_turn)
    (V : type_of% @vale_separation)
    {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (he : F p x=x)
    (hm : ∀ t, 0 < t → t < p → F t x ≠ x)
    (ht : ¬ArcWidePair x p (odds p x) 16) :
    ∃ j, F j x=1 := by
  by_contra! hn
  have l : ArcLoop x p (odds p x) := ⟨⟨hx,hn⟩,hp,he,rfl,arc_simple he hm⟩
  obtain ⟨hh,h0,hu⟩ := C l ht
  obtain ⟨_,h1,h2,_⟩ := T0 l.bad hp he l.count
  exact hu.not_gt (V (by omega) (by omega) h0.le hh)

theorem arc_remove {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (he : F p x=x)
    (hm : ∀ t, 0 < t → t < p → F t x ≠ x)
    (ht : ¬ArcWidePair x p (odds p x) 16) :
    ∃ j, F j x=1 :=
  arc_remove_of arc_cycle arc_turn vale_separation hx hp he hm ht
end
end Coverage.Direct
