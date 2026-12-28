import Coverage.SidExhaust
import Coverage.ArcStop
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
def SidNarrow (x p q : ℕ) : Prop :=
  ∀ i < p, ∀ j < p, F i x%2=1 → F j x%2=1 →
    50*(q*i+p*odds j x) ≤ 50*(q*j+p*odds i x)+99*q

theorem sid_remove_of (T0 : type_of% @arc_turn) (E : type_of% @sid_exhaust)
    {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (he : F p x=x)
    (hm : ∀ t, 0 < t → t < p → F t x ≠ x)
    (ht : SidNarrow x p (odds p x)) (hq : odds p x ≤ 10^27) :
    ∃ j, F j x=1 := by
  by_contra! hn
  have l : ArcLoop x p (odds p x) := ⟨⟨hx,hn⟩,hp,he,rfl,arc_simple he hm⟩
  obtain ⟨hh,_⟩ := T0 l.bad hp he l.count
  let k := (odds p x+49)/50
  have hs : SidSpan x p (odds p x) k := by
    intro i hi j hj h₁ h₂
    have := ht i hi j hj h₁ h₂
    unfold k
    omega
  exact E l (by unfold k;omega) (by unfold k;omega) hs (by unfold k;omega) hq

theorem sid_remove {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (he : F p x=x)
    (hm : ∀ t, 0 < t → t < p → F t x ≠ x)
    (ht : SidNarrow x p (odds p x)) (hq : odds p x ≤ 10^27) :
    ∃ j, F j x=1 :=
  sid_remove_of arc_turn sid_exhaust hx hp he hm ht hq
end
end Coverage.Direct
