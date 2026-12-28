import Coverage.Fiber
namespace Coverage
open Collatz InverseBudget Finset

/-- Return at a strictly positive short time. -/
def Returns (y : ℕ) : Prop := ∃ p : ℕ, 0 < p ∧ orbit T p y = y

def Source (y j n : ℕ) (u : ℕ × ℕ) (x t : ℕ) : Prop :=
  5 ≤ x ∧ x%2 = 1 ∧ 0 < t ∧ orbit T t x = y ∧ odds t x = u.1 ∧ Probe x t j n u.2

def Detect (y j n : ℕ) (u : ℕ × ℕ) : Prop := ∃ x t, Source y j n u x t

theorem unique_time {x y s t : ℕ} (h : ¬ Returns y) (hs : orbit T s x = y)
    (ht : orbit T t x = y) : s = t := by
  have aux (a b : ℕ) (ha : orbit T a x = y) (hb : orbit T b x = y) (hl : a < b) : False := by
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hl.le
    rw [orbit_join,ha] at hb
    exact h ⟨p,by omega,hb⟩
  exact le_antisymm (le_of_not_gt (aux t s ht hs)) (le_of_not_gt (aux s t hs ht))

def wt (a : ℕ) : ℚ := 18 / ((a:ℚ)+1)

theorem wt_pos (a : ℕ) : 0 < wt a := by unfold wt; positivity

theorem wt_diff (a : ℕ) : 36 / ((a:ℚ)+2)^2 ≤ wt a - wt (a+2) := by
  unfold wt
  push_cast
  field_simp
  linarith

theorem wt_sum {A : Finset ℕ} {l : ℕ} (hs : ∀ a ∈ A, 2*l+5 ≤ a ∧ a%2 = 1) :
    ∑ a ∈ A, 36 / ((a:ℚ)+2)^2 < wt (2*l+5) := by
  let g := fun i => 2*(l+i)+5
  let N := A.sup id+1
  have hi : Set.InjOn g (range N) := by
    intro a _ b _ he; dsimp [g] at he; omega
  have ha : A ⊆ (range N).image g := by
    intro a h
    obtain ⟨hl,ho⟩ := hs a h
    have hh : a ≤ A.sup id := le_sup (f:=id) h
    exact mem_image.mpr ⟨a/2-l-2,mem_range.mpr (by unfold N; omega),by dsimp [g]; omega⟩
  calc
    _ ≤ ∑ a ∈ (range N).image g, 36 / ((a:ℚ)+2)^2 :=
      sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)
    _ = ∑ i ∈ range N, 36 / ((g i:ℚ)+2)^2 := sum_image hi
    _ ≤ ∑ i ∈ range N, (wt (g i)-wt (g (i+1))) := by
      apply sum_le_sum
      intro i _
      rw [show g (i+1)=g i+2 by unfold g; omega]
      exact wt_diff (g i)
    _ = wt (2*l+5) - wt (g N) := by
      simpa [g] using sum_range_sub' (fun i => wt (g i)) N
    _ < _ := sub_lt_self _ (wt_pos _)

theorem point_sources {y j n : ℕ} {S : Finset (ℕ × ℕ)}
    (H : ∀ p ∈ S, Detect y j n p)
    (hu : ∀ p ∈ S, ∀ q ∈ S, ∀ x t s, Source y j n p x t → Source y j n q x s → t = s) :
    ∃ A : Finset ℕ, (∀ a ∈ A, ∃ p ∈ S, ∃ t, Source y j n p a t) ∧
      (S.card:ℚ) ≤ (∑ a ∈ A, 36 / ((a:ℚ)+2)^2) * 3^n := by
  classical
  unfold Detect at H
  choose! x t h using H
  let A := S.image x
  let U := fun a => S.filter (fun p => x p = a)
  have hc (a : ℕ) (ha : a ∈ A) : ((U a).card:ℚ) ≤ 36 / ((a:ℚ)+2)^2 * 3^n := by
    obtain ⟨p,hp,hpa⟩ := mem_image.mp ha
    have hb (q : ℕ × ℕ) (hq : q ∈ U a) : Source y j n q a (t p) := by
      obtain ⟨hs,hq'⟩ := mem_filter.mp hq
      have hq0 := h q hs
      have hp0 := h p hp
      rw [hq'] at hq0
      rw [hpa] at hp0
      rwa [hu p hp q hs _ _ _ hp0 hq0]
    have hi : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) (U a) := by
      intro q hq r hr he
      exact Prod.ext ((hb q hq).2.2.2.2.1.symm.trans (hb r hr).2.2.2.2.1) he
    have hf : ∀ u ∈ (U a).image Prod.snd, Probe a (t p) j n u := by
      intro u hh
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hh
      exact (hb q hq).2.2.2.2.2
    have hu' := fiber_upper hf
    rw [card_image_of_injOn hi] at hu'
    have hr : ((a:ℚ)+2)^2 * (U a).card ≤ 36 * (3:ℚ)^n := by exact_mod_cast hu'
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact hr
  have heq : (S.card:ℚ) = ∑ a ∈ A, ((U a).card:ℚ) := by
    have hh := sum_fiberwise_of_maps_to (s:=S) (t:=A) (g:=x)
      (fun p hp => mem_image_of_mem x hp) (fun _ => (1:ℚ))
    simpa [U] using hh.symm
  refine ⟨A,?_,?_⟩
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact ⟨p,hp,t p,h p hp⟩
  rw [heq]
  calc
    _ ≤ ∑ a ∈ A, 36 / ((a:ℚ)+2)^2 * 3^n := sum_le_sum hc
    _ = (∑ a ∈ A, 36 / ((a:ℚ)+2)^2) * 3^n := (sum_mul _ _ _).symm

theorem point_general {y j n l : ℕ} {S : Finset (ℕ × ℕ)}
    (H : ∀ p ∈ S, Detect y j n p)
    (hm : ∀ p ∈ S, ∀ x t, Source y j n p x t → 2*l+5 ≤ x)
    (hu : ∀ p ∈ S, ∀ q ∈ S, ∀ x t s, Source y j n p x t → Source y j n q x s → t = s) :
    (S.card:ℚ) < wt (2*l+5) * 3^n := by
  obtain ⟨A,hsrc,hc⟩ := point_sources H hu
  have hA : ∀ a ∈ A, 2*l+5 ≤ a ∧ a%2 = 1 := by
    intro a ha
    obtain ⟨p,hp,t,h⟩ := hsrc a ha
    exact ⟨hm p hp a t h,h.2.1⟩
  exact hc.trans_lt (mul_lt_mul_of_pos_right (wt_sum hA) (by positivity))

theorem point {y j n : ℕ} {S : Finset (ℕ × ℕ)} (hy : ¬ Returns y)
    (hs : ∀ p ∈ S, Detect y j n p) : S.card < 3*3^n := by
  have h := point_general (l:=0) hs (fun _ _ _ _ h => h.1)
    (fun _ _ _ _ _ _ _ hp hq => unique_time hy hp.2.2.2.1 hq.2.2.2.1)
  rw [show wt (2*0+5)=3 by norm_num [wt]] at h
  exact_mod_cast h
end Coverage
