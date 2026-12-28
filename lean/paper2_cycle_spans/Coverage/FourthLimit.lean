import Coverage.FourthCount
import Coverage.FourthMass
import Coverage.SidCoprime
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Finset

theorem width_spec {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) :
    (width q y:ℤ) = diff q y (q-1) := by
  have hq := b.band.size
  have := diff_lower (by omega : 2 ≤ q) (curve_strict b) (by omega : q-1 < q)
  unfold width
  omega

theorem width_acc {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    {i : ℕ} (hi : i < q) : y i+i*(width q y:ℤ) ≤ y 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hd := diff_decr (curve_strict b) (show i+1 ≤ q-1 by omega) (by omega)
    rw [diff_succ,←width_spec b] at hd
    have hh : (width q y:ℤ) ≤ y i-y (i+1) := by omega
    push_cast
    linarith only [ih (by omega),hh]

theorem width_upper {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) :
    (2*(q:ℤ)-1)*width q y ≤ y 0 := by
  have hq := b.band.size
  have h := width_acc b (by omega : q-1 < q)
  rw [Nat.cast_sub (by omega : 1 ≤ q)] at h
  push_cast at h
  have hd := diff_decr (curve_strict b) (by omega : 0 ≤ q-1) (by omega)
  rw [←width_spec b,diff_base] at hd
  have hu : (width q y:ℤ) ≤ 2*y (q-1)-y 0 := by omega
  linarith only [h,hu]

theorem width_delta {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hl : 0 < Sep.delta p q) : 918*Sep.delta p q*width q y ≤ 614 := by
  obtain ⟨X,hx,hh⟩ := sid_peak b.band b.data
  have hq : (306:ℝ) ≤ q := by exact_mod_cast b.band.size
  have hq' : 0 < (q:ℝ) := by linarith
  have hm : (2*(q:ℝ)-1)*width q y ≤ X :=
    le_trans (by exact_mod_cast width_upper b) (hh 0 (by have := b.band.size;omega)).2
  have hg : 612*(q:ℝ) ≤ 307*(2*q-1) := by linarith
  have ht := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*Sep.delta p q)
  have hu := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ Sep.delta p q*width q y)
  apply le_of_mul_le_mul_left _ hq'
  linarith only [hx,ht,hu]

theorem width_start {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) :
    2*(q:ℤ)-1 ≤ diff q y 0 ∧ diff q y 0 < 2*width q y ∧ diff q y 0%2=1 := by
  have hq := b.band.size
  have hg := curve_strict b
  have he := diff_end (by omega : 2 ≤ q) (hg 0 (by omega))
  have hh := diff_lower (by omega : 2 ≤ q) hg (by omega : 0 < q)
  have ht := (b.data.parity 0 (by omega)).1
  rw [b.data.base] at ht
  rw [width_spec b]
  have hu := diff_base q y
  omega

theorem fourth_limit_of (B : type_of% @four_data) (P : type_of% @pell_bound)
    (U : type_of% @width_delta) (C : type_of% @curve_small)
    {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    306 ≤ q ∧ q.Coprime p ∧ 0 < Sep.delta p q ∧ 4*q*Sep.delta p q < 1 ∧
    ∃ m : ℕ, 918*Sep.delta p q*m ≤ 614 ∧
      ∀ t : ℕ, q ≤ t+1+(t+1+m/3^t)*pell t := by
  obtain ⟨y,a,b,_⟩ := B hx hb l
  obtain ⟨_,_,_,hl,_⟩ := arc_turn l.bad l.pos l.back l.count
  exact ⟨b.band.size,sid_coprime b.band,hl,C b,width q y,U b hl,P b⟩

theorem fourth_limit {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    306 ≤ q ∧ q.Coprime p ∧ 0 < Sep.delta p q ∧ 4*q*Sep.delta p q < 1 ∧
    ∃ m : ℕ, 918*Sep.delta p q*m ≤ 614 ∧
      ∀ t : ℕ, q ≤ t+1+(t+1+m/3^t)*pell t :=
  fourth_limit_of four_data pell_bound width_delta curve_small hx hb l

end Coverage.CoprimeAttack.Fourth
