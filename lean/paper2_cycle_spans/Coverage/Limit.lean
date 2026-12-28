import Coverage.Layer
import FirstMerge.Goal
namespace Coverage
open Collatz InverseBudget InverseBarrier Finset

theorem positive_orbit {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < orbit T t x := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    have step (u : ℕ) (h : 0 < u) : 0 < T u := by unfold T; split <;> omega
    rw [orbit_succ']; exact step _ ih

theorem clock_hits {x k : ℕ} (hx : 0 < x) (hk : 0 < k) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 2*k+x ∧ odds t x = k := by
  have htop : k ≤ odds (2*k+x) x := by
    by_contra! h
    have h0 := times_bound (2*k+x) x
    have h1 := Nat.le_mul_of_pos_right (2^(2*k+x)) (positive_orbit hx (2*k+x))
    have he := Nat.mul_le_mul_right x (Nat.pow_le_pow_right
      (by decide : 0 < 2) (show 2*odds (2*k+x) x ≤ 2*k by omega))
    have h2 := h1.trans (h0.trans he)
    rw [pow_add] at h2
    exact (Nat.not_lt_of_ge h2)
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n:=x)) (by positivity))
  have he : ∃ t, k ≤ odds t x := ⟨_,htop⟩
  have hs := Nat.find_spec he
  have hh := Nat.find_min' he htop
  have hmin := fun m (hm : m < Nat.find he) => Nat.find_min he hm
  generalize Nat.find he = t at hs hh hmin
  cases t with
  | zero => simp [odds] at hs; omega
  | succ t =>
    have h := hmin t (Nat.lt_succ_self _)
    rw [odds] at hs
    exact ⟨t+1,by omega,hh,by rw [odds]; omega⟩

theorem bad_large {x : ℕ} (h : Bad x) : 5 ≤ x := by
  have hx := h.1
  by_contra! h0
  interval_cases x
  · exact h.2 0 rfl
  · exact h.2 1 rfl
  · exact h.2 5 rfl
  · exact h.2 2 rfl

theorem least_odd {x : ℕ} (h : LeastBad x) : x%2=1 := by
  have h1 := h.2 _ h.1.next
  have h2 := h.1.1
  unfold T at h1
  split at h1 <;> omega

theorem thin_root_of (S0 : type_of% @single) (h : Thin) :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, orbit collatz k n = 1 := by
  classical
  intro n hn
  by_contra! fail
  have he : ∃ a, Bad a := ⟨n,hn,fun t e => by
    obtain ⟨k,hk⟩ := FirstMerge.ordinary_of_short t e
    exact fail k hk⟩
  let x := Nat.find he
  have hb : LeastBad x := ⟨Nat.find_spec he,fun _ => Nat.find_min' he⟩
  obtain ⟨k,hk,hK⟩ := h (33*x^2+1)
  obtain ⟨t,ht,_,ho⟩ := clock_hits hb.1.1 hk
  obtain ⟨j,r,U,hU,hc⟩ := S0 (bad_large hb.1) (least_odd hb) ht
  rw [ho] at hU
  have hq := hK _ _ _ _ (bad_large (hb.1.along t)) hU
  have hp : 0 < U.card := Nat.pos_of_ne_zero (fun hz => by
    rw [hz,mul_zero] at hc
    exact (by positivity : 0 < (3:ℕ)^r).not_ge hc)
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (33*x^2)) hp).not_ge (hq.trans hc)

theorem thin_root (h : Thin) : ∀ n : ℕ, 0 < n → ∃ k : ℕ, orbit collatz k n = 1 :=
  thin_root_of single h

theorem checked_all (H : FirstMerge.AllReachOne) (m : ℕ) : ∃ L : ℕ, Checked m L := by
  induction m with
  | zero => exact ⟨0,fun _ _ h => by omega⟩
  | succ m ih =>
    obtain ⟨L,hL⟩ := ih
    by_cases hm : 0 < m
    · obtain ⟨s,hs⟩ := FirstMerge.short_of_all H hm
      refine ⟨max L s,?_⟩
      intro x hx h
      by_cases he : x=m
      · exact ⟨s,le_max_right _ _,by rw [he]; exact hs⟩
      obtain ⟨t,ht,hy⟩ := hL x hx (by omega)
      exact ⟨t,ht.trans (le_max_left _ _),hy⟩
    · exact ⟨0,fun _ _ _ => by omega⟩

theorem uniform_of (F0 : type_of% @finite) (H : FirstMerge.AllReachOne) : Uniform := by
  intro B
  obtain ⟨L,hL⟩ := checked_all H (2*(9*B)+5)
  refine ⟨L,?_⟩
  intro k hk y j n S hy hS
  have h : (2*(9*B)+6)*S.card < 18*3^n := F0 hL hk hy hS
  rw [add_mul,← mul_assoc,mul_assoc 2 9 B] at h
  simp only [mul_assoc] at h
  omega

theorem thin_of_uniform (h : Uniform) : Thin := by
  intro B
  obtain ⟨K,hK⟩ := h B
  exact ⟨K+1,by omega,hK _ (by omega)⟩

theorem limit_of (F0 : type_of% @finite) (S0 : type_of% @single) :
    ((∀ n : ℕ, 0 < n → ∃ k : ℕ, orbit collatz k n = 1) ↔ Uniform) ∧
    (Uniform ↔ Thin) := by
  have hu : FirstMerge.AllReachOne → Uniform := uniform_of F0
  exact ⟨⟨hu,fun h => thin_root_of S0 (thin_of_uniform h)⟩,
    ⟨thin_of_uniform,fun h => hu (thin_root_of S0 h)⟩⟩

theorem limit :
    ((∀ n : ℕ, 0 < n → ∃ k : ℕ, orbit collatz k n = 1) ↔ Uniform) ∧
    (Uniform ↔ Thin) := limit_of finite single
end Coverage
