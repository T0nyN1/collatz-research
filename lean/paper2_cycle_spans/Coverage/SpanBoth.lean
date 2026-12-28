import Coverage.SpanNext
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_both_of (O : type_of% @span_odd) (G : type_of% @peak_gate_odd)
    {x t z : ℕ} {c : ℤ} (hx : 1<x)
    (lo : SpanCan x t z (c-2^t))
    (hi : SpanCan x t (3*z) (3*c+2^(t+1))) :
    SpanCan x (t+1) (3*z) (3*c+2^t) := by
  intro n hn h
  obtain ⟨y,hy,ho,he,ht⟩ := O hn h
  have hz : RollHit n y := ⟨0,1,ht.symm⟩
  suffices hm : AltVia x y from hm.back hz
  by_cases hw : y=1
  · exact ⟨1,by decide,hx,by rw [hw];exact RollHit.refl _⟩
  obtain ⟨i,_,hg|hg⟩ := G (by omega : 1<y) ho
  · have hb : AltVia x (3*y+2) := by
      apply hi _ (by omega)
      push_cast
      rw [pow_succ]
      linear_combination 3*he
    exact hb.back ⟨i,i,hg⟩
  · have ha : AltVia x (y-1) := by
      apply lo _ (by omega)
      rw [Nat.cast_sub hy]
      push_cast
      linear_combination he
    exact ha.back ⟨i,i,hg⟩

theorem span_both {x t z : ℕ} {c : ℤ} (hx : 1<x)
    (lo : SpanCan x t z (c-2^t))
    (hi : SpanCan x t (3*z) (3*c+2^(t+1))) :
    SpanCan x (t+1) (3*z) (3*c+2^t) :=
  span_both_of span_odd peak_gate_odd hx lo hi

end
end Coverage.Direct
