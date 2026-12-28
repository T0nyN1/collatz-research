import Coverage.SidGuard
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
def SidThree (p q : ℕ) : Prop :=
  (p=301994 ∧ q=190537) ∨ (p=17087915 ∧ q=10781274) ∨ (p=630138897 ∧ q=397573379)

set_option maxHeartbeats 1200000 in
theorem sid_small_of (G : type_of% @sid_guard) (D : type_of% @arc_brackets)
    {p q : ℕ} (b : ArcBand p q) (hl : 0 < Sep.delta p q)
    (hu : 4*q*Sep.delta p q < 1) (hq : q ≤ 6000000000) : SidThree p q := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := D
  norm_num [Sep.delta] at ha hb hc hd
  have := b.size
  by_cases hx0 : q ≤ 15000
  · have hr : SidRow 1054 665 306 15000 := by
      right
      norm_num [Sep.delta]
      refine ⟨?_,?_,?_⟩ <;> linarith only [ha,hb,hc,hd]
    have ht := G b hl hu (show 306 ≤ q by omega) hx0 (by decide) hr
    rw [ht.1,ht.2] at hl
    norm_num [Sep.delta] at hl
    exfalso
    linarith only [ha,hb,hc,hd,hl]
  by_cases hx1 : q ≤ 35000
  · have hr : SidRow 24727 15601 15001 35000 := by
      left
      norm_num [Sep.delta]
      constructor <;> linarith only [ha,hb,hc,hd]
    have ht := G b hl hu (show 15001 ≤ q by omega) hx1 (by decide) hr
    rw [ht.1,ht.2] at hu
    norm_num [Sep.delta] at hu
    exfalso
    linarith only [ha,hb,hc,hd,hu]
  by_cases hx2 : q ≤ 100000
  · have hr : SidRow 125743 79335 35001 100000 := by
      left
      norm_num [Sep.delta]
      constructor <;> linarith only [ha,hb,hc,hd]
    have ht := G b hl hu (show 35001 ≤ q by omega) hx2 (by decide) hr
    rw [ht.1,ht.2] at hu
    norm_num [Sep.delta] at hu
    exfalso
    linarith only [ha,hb,hc,hd,hu]
  by_cases hx3 : q ≤ 6000000
  · have hr : SidRow 301994 190537 100001 6000000 := by
      left
      norm_num [Sep.delta]
      constructor <;> linarith only [ha,hb,hc,hd]
    have ht := G b hl hu (show 100001 ≤ q by omega) hx3 (by decide) hr
    exact Or.inl ht
  by_cases hx4 : q ≤ 40000000
  · have hr : SidRow 17087915 10781274 6000001 40000000 := by
      left
      norm_num [Sep.delta]
      constructor <;> linarith only [ha,hb,hc,hd]
    have ht := G b hl hu (show 6000001 ≤ q by omega) hx4 (by decide) hr
    exact Or.inr (Or.inl ht)
  by_cases hx5 : q ≤ 100000000
  · have hr : SidRow 85137581 53715833 40000001 100000000 := by
      right
      norm_num [Sep.delta]
      refine ⟨?_,?_,?_⟩ <;> linarith only [ha,hb,hc,hd]
    have ht := G b hl hu (show 40000001 ≤ q by omega) hx5 (by decide) hr
    rw [ht.1,ht.2] at hl
    norm_num [Sep.delta] at hl
    exfalso
    linarith only [ha,hb,hc,hd,hl]
  by_cases hx6 : q ≤ 220000000
  · have hr : SidRow 272500658 171928773 100000001 220000000 := by
      left
      norm_num [Sep.delta]
      constructor <;> linarith only [ha,hb,hc,hd]
    have ht := G b hl hu (show 100000001 ≤ q by omega) hx6 (by decide) hr
    rw [ht.1,ht.2] at hu
    norm_num [Sep.delta] at hu
    exfalso
    linarith only [ha,hb,hc,hd,hu]
  by_cases hx7 : q ≤ 6000000000
  · have hr : SidRow 630138897 397573379 220000001 6000000000 := by
      left
      norm_num [Sep.delta]
      constructor <;> linarith only [ha,hb,hc,hd]
    have ht := G b hl hu (show 220000001 ≤ q by omega) hx7 (by decide) hr
    exact Or.inr (Or.inr ht)
  exact (hx7 hq).elim

theorem sid_small {p q : ℕ} (b : ArcBand p q) (hl : 0 < Sep.delta p q)
    (hu : 4*q*Sep.delta p q < 1) (hq : q ≤ 6000000000) : SidThree p q :=
  sid_small_of sid_guard arc_brackets b hl hu hq
end
end Coverage.Direct
