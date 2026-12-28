import Coverage.ArcLimit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Shade Real

theorem sid_large_of (B : type_of% @arc_brackets) (S : type_of% @arc_separation)
    {p q : ℕ} (hh : 0 < Sep.delta p q) (hu : (q:ℝ)^2*Sep.delta p q < 72000000)
    (ht : q ≤ 10^27) : q ≤ 6000000000 := by
  by_contra! h₀
  have hp : 0 < q := by omega
  have hd : (q:ℝ)^2*Sep.delta p q ≤ ((72000000:ℕ):ℝ) := by simpa using hu.le
  obtain ⟨⟨ha,hb⟩,⟨hc,hd'⟩⟩ := B
  norm_num [Sep.delta] at ha hb hc hd'
  have f0 : FarSlope 60000000000 300000000000 := by
    apply arc_det (Q:=137528045312) (M:=217976794617) (by decide)
      (by decide) (by decide) (by decide)
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) 300000000000),←abs_mul,abs_le]
    norm_num [Sep.delta]
    constructor <;> linarith only [ha,hb,hc,hd']
  have h0 := arc_barrier f0 hp (show 6000000000 ≤ q by omega)
    (by decide : 300000000000*72000000 < 6000000000^2) hh hd
  have f1 : FarSlope 10000000000000 40000000000000 := by
    apply arc_det (Q:=11571718688839) (M:=18340740190704) (by decide)
      (by decide) (by decide) (by decide)
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) 40000000000000),←abs_mul,abs_le]
    norm_num [Sep.delta]
    constructor <;> linarith only [ha,hb,hc,hd']
  have h1 := arc_barrier f1 hp (show 60000000000 ≤ q by omega)
    (by decide : 40000000000000*72000000 < 60000000000^2) hh hd
  have f2 : FarSlope 100000000000000000 400000000000000000 := by
    apply arc_det (Q:=130441933147714940) (M:=206745572560704147) (by decide)
      (by decide) (by decide) (by decide)
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) 400000000000000000),←abs_mul,abs_le]
    norm_num [Sep.delta]
    constructor <;> linarith only [ha,hb,hc,hd']
  have h2 := arc_barrier f2 hp (show 10000000000000 ≤ q by omega)
    (by decide : 400000000000000000*72000000 < 10000000000000^2) hh hd
  have f3 : FarSlope 10000000000000000000 400000000000000000000 := by
    apply arc_det (Q:=205632218873398596256) (M:=325919355854421968365) (by decide)
      (by decide) (by decide) (by decide)
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) 400000000000000000000),←abs_mul,abs_le]
    norm_num [Sep.delta]
    constructor <;> linarith only [ha,hb,hc,hd']
  have h3 := arc_barrier f3 hp (show 100000000000000000 ≤ q by omega)
    (by decide : 400000000000000000000*72000000 < 100000000000000000^2) hh hd
  exact ht.not_gt (arc_barrier S.2 hp (show 10^19 ≤ q by omega)
    (by decide : 2*10^28*72000000 < (10^19)^2) hh hd)

theorem sid_large {p q : ℕ} (hh : 0 < Sep.delta p q)
    (hu : (q:ℝ)^2*Sep.delta p q < 72000000)
    (ht : q ≤ 10^27) : q ≤ 6000000000 :=
  sid_large_of arc_brackets arc_separation hh hu ht
end
end Coverage.Direct
