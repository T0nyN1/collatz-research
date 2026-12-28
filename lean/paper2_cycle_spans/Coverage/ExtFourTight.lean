import Coverage.ExtFourRank
import Coverage.FourthTightEscape
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.CoprimeAttack.Fourth

theorem ext_four_tight_of (D : type_of% @ext_four_data) (H : type_of% @tight_slope)
    {w x p q : ℕ} (hx : ∀ i,w≤arcOdd x i) (ht : ∀ i,256*arcOdd x i≤769*w)
    (hs0 : ∀ i,arcLen x i≤2) (l : ArcLoop x p q) :
    ∃ y a, TightBoard p q y a := by
  obtain ⟨y,a,b,h⟩ := D hx (fun i => by have := ht i;omega) hs0 l
  have c := arc_ticks l
  have := b.band.size
  have := b.band.low
  have := b.band.high
  have h0 : 256*y 0 ≤ 769*(w:ℤ) := by
    obtain ⟨i,he⟩ := track_back c b h (by omega : 0 < q)
    rw [he,b.data.base,one_mul]
    exact_mod_cast ht i
  have ho (r : ℕ) (hr : r < q) (he : p+q/496 < q+r) : a r = 1 := by
    by_contra! hn
    have ha : a r=2 := by have := b.data.low r hr;omega
    have hh := b.data.rule r hr
    rw [arcFac,arcJump,ite_eq_left (by omega),ite_eq_left (by omega),ha] at hh
    obtain ⟨i,hi⟩ := track_back c b h hr
    rw [ha] at hi
    have hm : w ≤ arcOdd x i := hx _
    have hg := H b h0 (show q+r-p < q by omega) (by omega)
    omega
  exact ⟨y,a,b.band,⟨b.data.rule,b.data.pos,b.data.low,fun r hr hh => ho r hr (by omega),
    b.data.parity,b.data.base⟩,b.down,ho⟩

theorem ext_four_tight {w x p q : ℕ} (hx : ∀ i,w≤arcOdd x i) (ht : ∀ i,256*arcOdd x i≤769*w)
    (hs0 : ∀ i,arcLen x i≤2) (l : ArcLoop x p q) :
    ∃ y a, TightBoard p q y a :=
  ext_four_tight_of ext_four_data tight_slope hx ht hs0 l


end
end Coverage.Direct
