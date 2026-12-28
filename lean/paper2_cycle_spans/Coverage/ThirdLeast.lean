import Coverage.ThirdLoop
import Coverage.LowCheck
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem third_least_of (S : type_of% @third_steps) (C : type_of% @third_loop)
    (R : type_of% @third_residue) {x : ℕ} (hx : LeastBad x) (hb : ThirdBound x) :
    (∃ p, 0<p ∧ F p x=x) ∧ (x%81=28 ∨ x%81=37) := by
  obtain ⟨p,q,hp,hq,he,hf⟩ := C hx hb
  have prev (i : ℕ) : ∃ j, ShortOdd (arcOdd x j) (arcOdd x i) := by
    cases i with
    | zero =>
      have hz : arcOdd x 0=x := by
        rw [arcOdd,show arcTick x 0=0 by exact arc_unique hx.1.1 rfl (least_odd hx)]
        rfl
      have h := (S hx hb (q-1)).2
      rw [Nat.sub_add_cancel hq,hf] at h
      exact ⟨q-1,by rw [hz];exact h⟩
    | succ i => exact ⟨i,(S hx hb i).2⟩
  have hl (j : ℕ) : x≤arcOdd x j := hx.2 _ (hx.1.along _)
  have hm : 196608≤x := Pay.low_floor Pay.low_check hx.1
  obtain ⟨a,ha⟩ := prev q
  rw [hf] at ha
  obtain ⟨b,hb'⟩ := prev a
  obtain ⟨c,hc⟩ := prev b
  obtain ⟨d,hd⟩ := prev c
  exact ⟨⟨p,hp,he⟩,R (by omega : 14<x) (hl a) (hl b) (hl c) (hl d) (hb d) ha hb' hc hd⟩

theorem third_least {x : ℕ} (hx : LeastBad x) (hb : ThirdBound x) :
    (∃ p, 0<p ∧ F p x=x) ∧ (x%81=28 ∨ x%81=37) :=
  third_least_of third_steps third_loop third_residue hx hb

end
end Coverage.Direct
