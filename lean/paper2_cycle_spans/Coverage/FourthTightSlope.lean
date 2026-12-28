import Coverage.FourthGap
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Finset

def Tight (x : ℕ) : Prop := ∀ i, 256*arcOdd x i ≤ 769*x

theorem tight_four {x : ℕ} (ht : Tight x) : FourthBound x := by
  intro i
  have := ht i
  omega

theorem track_back {x p q : ℕ} {y a : ℕ → ℤ} (c : ArcClock x p q)
    (b : Board p q y a) (ht : Tracks x q y a) {r : ℕ} (hr : r < q) :
    ∃ i, y r = a r*arcOdd x i := by
  choose f hf he using ht
  have hm : Set.MapsTo f (range q : Finset ℕ) (range q : Finset ℕ) :=
    fun i _ => mem_range.mpr (hf i)
  have hi : Set.InjOn f ↑(range q) := by
    intro i hi j hj h
    apply c.unique _ (mem_range.mp hi) _ (mem_range.mp hj)
    have hh := he i
    rw [h,he j] at hh
    have h0 : a (f j) ≠ 0 := by have := (b.data.low _ (hf j)).1; omega
    exact_mod_cast (mul_left_cancel₀ h0 hh).symm
  obtain ⟨i,_,e⟩ := surjOn_of_injOn_of_card_le f hm hi le_rfl (mem_range.mpr hr)
  exact ⟨i,e ▸ he i⟩

theorem slope_left {q : ℕ} {y : ℕ → ℤ} (hc : ∀ r < q, 0 < curve q y r)
    {i : ℕ} (hi : i < q) {j : ℕ} (hj : j ≤ i) :
    (j:ℤ)*diff q y i ≤ y 0-y j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hd := diff_decr hc hj hi
    rw [diff_succ] at hd
    have ht : diff q y i ≤ y j-y (j+1) := by omega
    push_cast
    linarith only [ih (by omega),ht]

theorem slope_right {q : ℕ} {y : ℕ → ℤ} (hc : ∀ r < q, 0 < curve q y r)
    {i j : ℕ} (hi : i ≤ j) (hj : j < q) :
    y i-y j ≤ ((j:ℤ)-i)*diff q y i := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j he ih =>
    have hd := diff_decr hc (show i ≤ j+1 by omega) hj
    rw [diff_succ] at hd
    have ht : y j-y (j+1) ≤ diff q y i := by omega
    push_cast
    linarith only [ih (by omega),ht]

theorem chord {q : ℕ} {y : ℕ → ℤ} (hc : ∀ r < q, 0 < curve q y r)
    {i j : ℕ} (hi : i ≤ j) (hj : j < q) :
    (i:ℤ)*(y 0-y j) ≤ (j:ℤ)*(y 0-y i) := by
  have hl := slope_left hc (hi.trans_lt hj) le_rfl
  have hr := slope_right hc hi hj
  have h₁ : 0 ≤ (j:ℤ)-i := by omega
  linarith only [mul_le_mul_of_nonneg_left hl h₁,
    mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg i)]

theorem tight_anchor {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) :
    9*y (2*p-3*q) < 8*y 0 := by
  have := b.band.size
  have := b.band.low
  have := b.band.high
  have h₁ := b.data.rule (p-q) (by omega)
  have h₂ := b.data.rule (2*p-3*q) (by omega)
  have := (b.data.low (p-q) (by omega)).1
  have := (b.data.low (2*p-3*q) (by omega)).1
  rw [arcFac,arcJump,ite_eq_left (by omega),ite_eq_left (by omega),
    show q+(p-q)-p=0 by omega] at h₁
  rw [arcFac,arcJump,ite_eq_right (by omega),ite_eq_right (by omega),
    show 2*q+(2*p-3*q)-p=p-q by omega] at h₂
  omega

theorem tight_slope_of (Arg0 : type_of% @curve_strict) {p q x j : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (h0 : 256*y 0 ≤ 769*(x:ℤ)) (hj : j < q) (h : 3*(x:ℤ) < y j) :
    496*j < q := by
  have hq := b.band.size
  have hp := b.band.low
  have hu := b.band.high
  have hc := Arg0 b
  have ht := tight_anchor b
  have hh : j ≤ 2*p-3*q := by
    by_contra! hn
    have := diff_order (by omega : 2 ≤ q) hc hn.le hj
    omega
  have he := chord hc hh (by omega)
  have hd := diff_order (by omega : 2 ≤ q) hc (show 0 ≤ j by omega) hj
  have hs : 0 < (x:ℤ) := by omega
  have hj' : (j:ℤ)*(256*(3*x:ℤ)) ≤ ((2*p-3*q:ℕ):ℤ)*9*x := by
    linarith only [he,
      mul_le_mul_of_nonneg_left (show 3*(x:ℤ) ≤ y 0 by omega) (Int.natCast_nonneg j),
      mul_le_mul_of_nonneg_left ht.le (Int.natCast_nonneg j),
      mul_le_mul_of_nonneg_left (show 256*(y 0-y j) ≤ (x:ℤ) by omega)
        (Int.natCast_nonneg (2*p-3*q))]
  have : (j:ℤ)*(256*3) ≤ ((2*p-3*q:ℕ):ℤ)*9 := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [hj']
  omega

theorem tight_slope {p q x j : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (h0 : 256*y 0 ≤ 769*(x:ℤ)) (hj : j < q) (h : 3*(x:ℤ) < y j) :
    496*j < q :=
  tight_slope_of curve_strict b h0 hj h

end Coverage.CoprimeAttack.Fourth
