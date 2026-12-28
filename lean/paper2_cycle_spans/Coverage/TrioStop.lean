import Coverage.TrioHuge
import Coverage.TrioFinite
import Coverage.SidExhaust
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.RayAttack.Large

theorem trio_stop_of (T0 : type_of% @arc_turn) (S : type_of% @sid_exhaust)
    (C : type_of% @sid_cube) (V : type_of% @trio_finite) (H : type_of% @trio_huge)
    {x p q : ℕ} {y a : ℕ → ℤ} (l : ArcLoop x p q) (ht : ¬ArcWidePair x p q 0)
    (d : TrioBoard p q y a) : False := by
  obtain ⟨hq,hp,hu,hl,_⟩ := T0 l.bad l.pos l.back l.count
  let k := 2*q-p+1
  have hk : 3≤k := by unfold k;omega
  have hk' : k≤q := by unfold k;omega
  have hn : q≤50*k := by unfold k;omega
  have hs : SidSpan x p q k := by
    intro i hi j hj h₁ h₂
    unfold k
    by_contra! ho
    exact ht ⟨i,hi,j,hj,h₁,h₂,by omega⟩
  by_cases h : 10^540<q
  · exact H d h hl
  have hc := C d.band d.data hk' hl hk
  have hd : (q:ℝ)^2*Sep.delta p q < 72000000 := by
    have h₁ : (q:ℝ) ≤ 50*k := by exact_mod_cast hn
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg q) h₁ 3) hl.le
    have h₃ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    apply lt_of_mul_lt_mul_left _ h₃.le
    change (k:ℝ)^3*Sep.delta p q<576*q at hc
    linarith only [h₂,hc]
  exact S l (by omega) hk' hs hn (V hl hd (le_of_not_gt h))

theorem trio_stop {x p q : ℕ} {y a : ℕ → ℤ} (l : ArcLoop x p q) (ht : ¬ArcWidePair x p q 0)
    (d : TrioBoard p q y a) : False :=
  trio_stop_of arc_turn sid_exhaust sid_cube trio_finite trio_huge l ht d
end
end Coverage.Direct
