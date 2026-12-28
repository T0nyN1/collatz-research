import Coverage.ArcShift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def arcFour (q : ℕ) (f : ℕ → ℤ) (r : ℕ) := 
  arcShift q 0 f r - arcShift q 1 f r - arcShift q 2 f r + arcShift q 4 f r + arcShift q 7 f r - arcShift q 9 f r - arcShift q 10 f r + arcShift q 11 f r
def arcSix (q : ℕ) (f : ℕ → ℤ) (r : ℕ) := 
  arcShift q 0 f r - 2*arcShift q 1 f r + arcShift q 3 f r + arcShift q 5 f r - 2*arcShift q 8 f r + arcShift q 11 f r + arcShift q 13 f r - 2*arcShift q 15 f r + arcShift q 16 f r

structure ArcData (p q : ℕ) (y a : ℕ → ℤ) : Prop where
  rule : ArcRule p q y a
  pos : ∀ r < q, 0 < y r
  low : ∀ r < q, 1 ≤ a r ∧ a r ≤ 2
  high : ∀ r < q, p ≤ q+r+16 → a r = 1

structure ArcSignal (p q : ℕ) (R : ℤ) (u v : ℕ → ℤ) : Prop where
  rule : ArcRule p q u v
  bound : ∀ r < q, -R ≤ v r ∧ v r ≤ R
  quiet : ∀ r < q, p ≤ q+r → v r = 0

theorem arc_shift_bound {p q j r : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q)
    (d : ArcData p q y a) (hj : j ≤ 16) (hr : r<q) :
    1 ≤ arcShift q j a r ∧ arcShift q j a r ≤ 2 ∧ (p ≤ q+r → arcShift q j a r = 1) := by
  have := b.size
  have hi := b.high
  have lo := b.low
  have ht := arc_at_lt (by omega : j ≤ q) hr
  have hb := d.low _ ht
  have ha := d.high _ ht
  unfold arcShift
  by_cases hh : j ≤ r
  · rw [arcSc,ite_eq_left hh,one_mul]
    exact ⟨hb.1,hb.2,fun h => ha (by unfold arcAt; split <;> omega)⟩
  rw [arcSc,ite_eq_right hh,ha (by unfold arcAt; split <;>  omega)]
  omega

set_option maxHeartbeats 1600000 in
theorem arc_error_of (S : type_of% @arc_shift) {p q : ℕ} {y a : ℕ → ℤ}
    (b : ArcBand p q) (d : ArcData p q y a) :
    ArcSignal p q 4 (arcFour q y) (arcFour q a) ∧
    ArcSignal p q 6 (arcSix q y) (arcSix q a) := by
  have := b.size
  have hl : ∀ r < q, (-4 ≤ arcFour q a r ∧ arcFour q a r ≤ 4) ∧
      (-6 ≤ arcSix q a r ∧ arcSix q a r ≤ 6) ∧
      (p ≤ q+r → arcFour q a r = 0 ∧ arcSix q a r = 0) := by
    intro r hr
    obtain ⟨l0,h0,z0⟩ := arc_shift_bound b d (by decide : 0 ≤ 16) hr
    obtain ⟨l1,h1,z1⟩ := arc_shift_bound b d (by decide : 1 ≤ 16) hr
    obtain ⟨l2,h2,z2⟩ := arc_shift_bound b d (by decide : 2 ≤ 16) hr
    obtain ⟨l3,h3,z3⟩ := arc_shift_bound b d (by decide : 3 ≤ 16) hr
    obtain ⟨l4,h4,z4⟩ := arc_shift_bound b d (by decide : 4 ≤ 16) hr
    obtain ⟨l5,h5,z5⟩ := arc_shift_bound b d (by decide : 5 ≤ 16) hr
    obtain ⟨l7,h7,z7⟩ := arc_shift_bound b d (by decide : 7 ≤ 16) hr
    obtain ⟨l8,h8,z8⟩ := arc_shift_bound b d (by decide : 8 ≤ 16) hr
    obtain ⟨l9,h9,z9⟩ := arc_shift_bound b d (by decide : 9 ≤ 16) hr
    obtain ⟨l10,h10,z10⟩ := arc_shift_bound b d (by decide : 10 ≤ 16) hr
    obtain ⟨l11,h11,z11⟩ := arc_shift_bound b d (by decide : 11 ≤ 16) hr
    obtain ⟨l13,h13,z13⟩ := arc_shift_bound b d (by decide : 13 ≤ 16) hr
    obtain ⟨l15,h15,z15⟩ := arc_shift_bound b d (by decide : 15 ≤ 16) hr
    obtain ⟨l16,h16,z16⟩ := arc_shift_bound b d (by decide : 16 ≤ 16) hr
    unfold arcFour arcSix
    refine ⟨by omega,by omega,?_⟩
    intro hs
    rw [z0 hs,z1 hs,z2 hs,z3 hs,z4 hs,z5 hs,z7 hs,z8 hs,z9 hs,z10 hs,z11 hs,z13 hs,z15 hs,z16 hs]
    decide
  refine ⟨⟨?_,fun r hr => (hl r hr).1,fun r hr h => ((hl r hr).2.2 h).1⟩,
    ⟨?_,fun r hr => (hl r hr).2.1,fun r hr h => ((hl r hr).2.2 h).2⟩⟩
  · intro r hr
    unfold arcFour
    linear_combination S b (by omega : 0 ≤ q) d.rule r hr - S b (by omega : 1 ≤ q) d.rule r hr - S b (by omega : 2 ≤ q) d.rule r hr + S b (by omega : 4 ≤ q) d.rule r hr + S b (by omega : 7 ≤ q) d.rule r hr - S b (by omega : 9 ≤ q) d.rule r hr - S b (by omega : 10 ≤ q) d.rule r hr + S b (by omega : 11 ≤ q) d.rule r hr
  · intro r hr
    unfold arcSix
    linear_combination S b (by omega : 0 ≤ q) d.rule r hr - 2*S b (by omega : 1 ≤ q) d.rule r hr + S b (by omega : 3 ≤ q) d.rule r hr + S b (by omega : 5 ≤ q) d.rule r hr - 2*S b (by omega : 8 ≤ q) d.rule r hr + S b (by omega : 11 ≤ q) d.rule r hr + S b (by omega : 13 ≤ q) d.rule r hr - 2*S b (by omega : 15 ≤ q) d.rule r hr + S b (by omega : 16 ≤ q) d.rule r hr

theorem arc_error {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a) :
    ArcSignal p q 4 (arcFour q y) (arcFour q a) ∧
    ArcSignal p q 6 (arcSix q y) (arcSix q a) :=
  arc_error_of arc_shift b d
end
end Coverage.Direct
