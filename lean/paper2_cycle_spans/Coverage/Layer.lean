import Collatz.Basic.Defs
import Coverage.Fiber
import Coverage.Forward
import Coverage.Gate
import Coverage.Point
import Coverage.Shift
import InverseBudget
-- T289 (audit copy): import block pruned; removed: Coverage.Return
namespace Coverage
open Collatz InverseBudget Finset

/-- A finite set on a *single* odd layer at a fixed terminal integer. -/
def Layer (y k j n : ℕ) (S : Finset ℕ) := ∀ q ∈ S, Detect y j n (k,q)

def Narrow (B k : ℕ) : Prop :=
  ∀ (y j n : ℕ) (S : Finset ℕ), 5 ≤ y → Layer y k j n S → B*S.card ≤ 3^n

def Thin : Prop := ∀ B : ℕ, ∃ k : ℕ, 0 < k ∧ Narrow B k

def Uniform : Prop := ∀ B : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Narrow B k

def Checked (m L : ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → x < m → ∃ t : ℕ, t ≤ L ∧ orbit T t x = 1

theorem unique_clock {x y s t : ℕ} (hy : 0 < y) (hs : orbit T s x = y)
    (ht : orbit T t x = y) (ho : odds s x = odds t x) : s = t := by
  have aux (a b : ℕ) (ha : orbit T a x = y) (hb : orbit T b x = y)
      (he : odds a x = odds b x) (hl : a < b) : False := by
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hl.le
    rw [orbit_join,ha] at hb
    rw [odds_join,ha] at he
    have h0 : odds p y = 0 := by omega
    have h := times_bound p y
    rw [hb,h0] at h
    simp at h
    exact (Nat.not_lt_of_ge h)
      (by simpa using (Nat.mul_lt_mul_of_pos_right
        (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show p ≠ 0 by omega)) hy))
  exact le_antisymm (le_of_not_gt (aux t s ht hs ho.symm)) (le_of_not_gt (aux s t hs ht ho))

theorem layer_bound {y k j n l : ℕ} {S : Finset ℕ} (hy : 0 < y) (hs : Layer y k j n S)
    (hm : ∀ x t : ℕ, 5 ≤ x → x%2 = 1 → 0 < t → orbit T t x = y → odds t x = k → 2*l+5 ≤ x) :
    (2*l+6) * S.card < 18*3^n := by
  let g : ℕ → ℕ × ℕ := fun q => (k,q)
  have hi : Set.InjOn g S := fun _ _ _ _ h => congrArg Prod.snd h
  have hL : ∀ u ∈ S.image g, Detect y j n u := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    exact hs q hq
  have hK : ∀ u ∈ S.image g, u.1 = k := by
    intro u hu
    obtain ⟨q,_,rfl⟩ := mem_image.mp hu
    rfl
  have h1 : ∀ p ∈ S.image g, ∀ x t, Source y j n p x t → 2*l+5 ≤ x := by
    intro p hp x t h
    exact hm x t h.1 h.2.1 h.2.2.1 h.2.2.2.1 (h.2.2.2.2.1.trans (hK p hp))
  have h2 : ∀ p ∈ S.image g, ∀ q ∈ S.image g, ∀ x t s,
      Source y j n p x t → Source y j n q x s → t = s := by
    intro p hp q hq x t s ht hu
    exact unique_clock hy ht.2.2.2.1 hu.2.2.2.1
      (by rw [ht.2.2.2.2.1,hu.2.2.2.2.1,hK p hp,hK q hq])
  have h := point_general hL h1 h2
  rw [card_image_of_injOn hi,wt,div_mul_eq_mul_div,lt_div_iff₀ (by positivity),mul_comm] at h
  rw [← Nat.cast_add_one] at h
  exact_mod_cast h

theorem odds_time (t x : ℕ) : odds t x ≤ t := by
  induction t with
  | zero => simp [odds]
  | succ t ih => rw [odds]; omega

theorem one_small (s : ℕ) : orbit T s 1 = 1 ∨ orbit T s 1 = 2 := by
  induction s with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [orbit_succ']
    rcases ih with h|h <;> rw [h] <;> decide

theorem finite_of (L0 : type_of% @layer_bound) :
    ∀ {l L k y j n : ℕ} {S : Finset ℕ}, Checked (2*l+5) L → L ≤ k →
      5 ≤ y → Layer y k j n S → (2*l+6)*S.card < 18*3^n := by
  intro l L k y j n S h hL hy hS
  apply L0 (by omega) hS
  intro x t hx _ _ he ho
  by_contra! hl
  obtain ⟨a,ha,hx1⟩ := h x (by omega) hl
  have hi : a ≤ t := ha.trans (hL.trans (ho.ge.trans (odds_time _ _)))
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [orbit_join,hx1] at he
  have hb := one_small b
  omega

theorem finite {l L k y j n : ℕ} {S : Finset ℕ} (h : Checked (2*l+5) L) (hL : L ≤ k)
    (hy : 5 ≤ y) (hS : Layer y k j n S) : (2*l+6)*S.card < 18*3^n :=
  finite_of layer_bound h hL hy hS

theorem single_of (F : type_of% @fiber) :
    ∀ {x t : ℕ}, 5 ≤ x → x%2 = 1 → 0 < t →
      ∃ (j n : ℕ) (S : Finset ℕ), Layer (orbit T t x) (odds t x) j n S ∧
        3^n ≤ 33*x^2*S.card := by
  intro x t hx ho ht
  obtain ⟨s,_,_,_,hf⟩ := F hx
  obtain ⟨S,hs,hc,_⟩ := hf t
  exact ⟨18*s,12*s,S,fun q hq => ⟨x,t,hx,ho,ht,rfl,rfl,hs q hq⟩,hc⟩

theorem single {x t : ℕ} (hx : 5 ≤ x) (ho : x%2 = 1) (ht : 0 < t) :
    ∃ (j n : ℕ) (S : Finset ℕ), Layer (orbit T t x) (odds t x) j n S ∧
      3^n ≤ 33*x^2*S.card := single_of fiber hx ho ht

/-- The true trit extension q=0 has no such witness for x at least nine. -/
theorem fixed_zero {x t j n : ℕ} (hx : 9 ≤ x) : ¬ Probe x t j n 0 := by
  rintro ⟨_,u,s,_,_,hy,hh⟩
  simp only [Nat.add_zero,sub_self,mul_zero] at hy hh
  have hu : u < 4 := by
    by_contra! hu
    exact (not_lt.mpr (mul_nonneg (by positivity)
      (sub_nonneg.mpr (by exact_mod_cast hu : (4:ℚ) ≤ u)))) hh
  have hs (s : ℕ) : ∀ u : ℕ, u ∈ ([0,1,2,3,4,5,8] : List ℕ) →
      orbit T s u ∈ ([0,1,2,3,4,5,8] : List ℕ) := by
    induction s with
    | zero => exact fun _ h => h
    | succ s ih =>
      intro u h
      rw [orbit_succ']
      specialize ih u h
      simp at ih
      rcases ih with h|h|h|h|h|h|h <;> rw [h] <;> decide
  have hh' := hs s u (by simp; omega)
  rw [hy] at hh'
  simp at hh'
  omega
end Coverage
