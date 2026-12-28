import Coverage.RecutAvoid
import Coverage.RecutPick
import Coverage.TrioFlareCover
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio
set_option exponentiation.threshold 1024

theorem recut_stop_of (A : type_of% @recut_pick) (B : type_of% @recut_avoid) (C : type_of% @flare_cover)
    {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ} (ha : 0<a)
    (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ J s d, J≤t ∧ J<L ∧ Recut x J s d ∧
      d%32≠23 ∧ (3^s*d)%256≠43 ∧ (s=2 → ¬ 2^263 ∣ d+1) := by
  obtain ⟨J,s,d,hu,hl,r⟩ := A p ha h ht
  obtain ⟨hb,hc⟩ := B r
  refine ⟨J,s,d,hu,hl,r,hb,hc,?_⟩
  rintro rfl hd
  have := C p hd r.edge
  omega

theorem recut_stop {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ} (ha : 0<a)
    (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ J s d, J≤t ∧ J<L ∧ Recut x J s d ∧
      d%32≠23 ∧ (3^s*d)%256≠43 ∧ (s=2 → ¬ 2^263 ∣ d+1) :=
  recut_stop_of recut_pick recut_avoid flare_cover p ha h ht

end
end Coverage.Direct
