import Coverage.FourthCurve
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct

def diff (q : ℕ) (y : ℕ → ℤ) (r : ℕ) : ℤ := arcShift q 1 y r - y r

theorem diff_base (q : ℕ) (y : ℕ → ℤ) : diff q y 0 = 2*y (q-1)-y 0 := by
  simp [diff,arcShift,arcAt,arcSc]

theorem diff_succ (q : ℕ) (y : ℕ → ℤ) (r : ℕ) : diff q y (r+1) = y r-y (r+1) := by
  simp [diff,arcShift,arcAt,arcSc]

theorem diff_end {q : ℕ} {y : ℕ → ℤ} (hq : 2 ≤ q) (h : 0 < curve q y 0) :
    diff q y 0+1 ≤ 2*diff q y (q-1) := by
  have he : diff q y (q-1) = y (q-2)-y (q-1) := by
    rw [diff,arcShift,arcSc,arcAt,ite_eq_left (by omega),ite_eq_left (by omega),
      show q-1-1=q-2 by omega,one_mul]
  rw [diff_base,he]
  norm_num [curve,sidFour,arcShift,arcAt,arcSc] at h
  omega

theorem diff_decr {q : ℕ} {y : ℕ → ℤ} (h : ∀ r < q, 0 < curve q y r)
    {i j : ℕ} (hij : i ≤ j) (hj : j < q) :
    diff q y j+j ≤ diff q y i+i := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    have hc := h (j+1) hj
    have he : curve q y (j+1) = diff q y j-diff q y (j+1) := by
      cases j with
      | zero =>
        rw [diff_base,diff_succ]
        norm_num [curve,sidFour,arcShift,arcAt,arcSc,show q+1-2=q-1 by omega]
        ring
      | succ j =>
        rw [diff_succ,diff_succ]
        simp [curve,sidFour,arcShift,arcAt,arcSc]
        ring
    rw [he] at hc
    have := ih (by omega)
    omega

theorem diff_lower {q : ℕ} {y : ℕ → ℤ} (hq : 2 ≤ q) (h : ∀ r < q, 0 < curve q y r)
    {i : ℕ} (hi : i < q) : 2*(q:ℤ) - 1 - i ≤ diff q y i := by
  have := diff_end hq (h 0 (by omega))
  have := diff_decr h (show 0 ≤ q-1 by omega) (by omega)
  have := diff_decr h (show i ≤ q-1 by omega) (by omega)
  omega

theorem diff_sum {q : ℕ} {y : ℕ → ℤ} (hq : 2 ≤ q) (h : ∀ r < q, 0 < curve q y r)
    {i : ℕ} (hi : i < q) : 2*y i+i*(4*(q:ℤ)-3-i) ≤ 2*y 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hd := diff_lower hq h hi
    rw [diff_succ] at hd
    push_cast at hd ⊢
    linarith only [ih (by omega),hd]

theorem diff_low {q : ℕ} {y : ℕ → ℤ} (hq : 2 ≤ q) (h : ∀ r < q, 0 < curve q y r) :
    3*(q:ℤ)^2-q ≤ 2*y (q-1) := by
  have hd := diff_lower hq h (by omega : 0 < q)
  rw [diff_base] at hd
  have hu := diff_sum hq h (by omega : q-1 < q)
  rw [Nat.cast_sub (by omega : 1 ≤ q)] at hu
  push_cast at hu hd
  linarith only [hu,hd]

theorem diff_order {q : ℕ} {y : ℕ → ℤ} (hq : 2 ≤ q) (h : ∀ r < q, 0 < curve q y r)
    {i j : ℕ} (hij : i ≤ j) (hj : j < q) : y j ≤ y i := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    have hd := diff_lower hq h hj
    rw [diff_succ] at hd
    have := ih (by omega)
    omega

theorem diff_actual {x p q : ℕ} {y a : ℕ → ℤ} (hx : LeastBad x) (b : Board p q y a)
    (ht : Tracks x q y a) (h : ∀ r < q, 0 < curve q y r) :
    3*q^2 ≤ 4*x+q ∧ ∀ i, arcOdd x i+2*q ≤ 4*x+1 := by
  have hq : 2 ≤ q := by have := b.band.size;omega
  obtain ⟨j,hj⟩ : ∃ j, arcOdd x j = x := by
    refine ⟨0,?_⟩
    rw [arcOdd,show arcTick x 0 = 0 by exact arc_unique hx.1.1 rfl (least_odd hx)]
    rfl
  obtain ⟨r,hr,hx'⟩ := ht j
  rw [hj] at hx'
  have hs := b.data.low r hr
  have hb := diff_order hq h (show r ≤ q-1 by omega) (by omega)
  have hw : y (q-1) ≤ 2*(x:ℤ) :=
    hb.trans (hx'.trans_le (mul_le_mul_of_nonneg_right hs.2 (by positivity)))
  constructor
  · have := diff_low hq h
    exact_mod_cast (show 3*(q:ℤ)^2 ≤ 4*x+q by omega)
  intro i
  obtain ⟨s,hs',he⟩ := ht i
  have hz : (arcOdd x i:ℤ) ≤ y s := by
    rw [he]
    exact le_mul_of_one_le_left (by positivity) (b.data.low s hs').1
  have := diff_order hq h (show 0 ≤ s by omega) hs'
  have hd := diff_lower hq h (show 0 < q by omega)
  rw [diff_base] at hd
  omega

theorem fourth_gap_of (D : type_of% @four_data) (C : type_of% @curve_strict)
    {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    3*q^2 ≤ 4*x+q ∧ ∀ i, arcOdd x i+2*q ≤ 4*x+1 := by
  obtain ⟨y,a,b,t⟩ := D hx hb l
  exact diff_actual hx b t (C b)

theorem fourth_gap {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    3*q^2 ≤ 4*x+q ∧ ∀ i, arcOdd x i+2*q ≤ 4*x+1 :=
  fourth_gap_of four_data curve_strict hx hb l

end Coverage.CoprimeAttack.Fourth
