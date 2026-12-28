import Coverage.ExtFourLoop
import Coverage.ExtFourTight
import Coverage.ExtFourAnchor
import Coverage.ExtFourPower
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.CoprimeAttack.Fourth

set_option exponentiation.threshold 1500

theorem ext_four_exit_of (R : type_of% @ext_four_fork) (L : type_of% @ext_four_loop)
    (C : type_of% @ext_four_anchor) (D : type_of% @ext_four_tight)
    (U : type_of% @tight_huge) (A : type_of% @arc_turn)
    {w z N : ℕ} (hw : 1<w) (hn : 140^20*w^9≤N^20) (hz : 0<z) (ho : z%2=1) :
    RangeJoin w z (2*N+1) ∨ ExtFourPeak w z (2*N) := by
  by_contra! he
  obtain ⟨hb,hs⟩ := R hz ho he.1 he.2
  have h₁ (i) (hi : i≤N) : w≤arcOdd z i ∧ arcOdd z i<4*w ∧ ExtFourLow w (arcOdd z i) := by
    obtain ⟨h,h'⟩ := hb i hi
    have hu := ext_four_under h'
    have ht : arcOdd z i%2=1 := (arc_tick_spec hz i).2
    exact ⟨h,by omega,h'⟩
  obtain ⟨p,q,l,_,h₂,h₃⟩ := L (P:=ExtFourLow w) hw hn hz ho h₁ hs
  obtain ⟨hq,hw'⟩ := C (fun i => (h₂ i).1) (fun i => (h₂ i).2.1.le) h₃ l
  have ht (i) : 256*arcOdd z i≤769*w := by
    by_contra! hf
    exact (h₂ i).2.2 ⟨hf,fun hd => False.elim (hw'.not_ge hd)⟩
  obtain ⟨y,a,b⟩ := D (fun i => (h₂ i).1) ht h₃ l
  exact U b hq (A l.bad l.pos l.back l.count).2.2.2.1

theorem ext_four_exit {w z N : ℕ} (hw : 1<w) (hn : 140^20*w^9≤N^20) (hz : 0<z) (ho : z%2=1) :
    RangeJoin w z (2*N+1) ∨ ExtFourPeak w z (2*N) :=
  ext_four_exit_of ext_four_fork ext_four_loop ext_four_anchor ext_four_tight tight_huge
    arc_turn hw hn hz ho
end
end Coverage.Direct
