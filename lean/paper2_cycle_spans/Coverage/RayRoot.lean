import Coverage.SelectRay
namespace Coverage.Ray
open Collatz InverseBudget InverseOpt FirstMerge Finset

theorem rel_of_meet {t s x a : ℕ} (he : F s a = F t x) :
    Rel x a (speed s a / speed t x) :=
  ⟨t,s,he,div_mul_cancel₀ _ (speed_pos t x).ne'⟩

theorem repeat_better {x : ℕ} (hp : 0<x) (hx : ¬ Fresh x) :
    ∃ r, Rel x x r ∧ 1 < r := by
  obtain ⟨t,p,hh,ho,he⟩ := periodic_odd hp hx
  have hc : speed p (F t x)<1 := by
    rw [speed,G,div_lt_one (by positivity)]
    exact_mod_cast cycle_ratio hh ho he
  have ht : F t x = F (t+p) x := by rw [addF,he]
  have he' : speed (t+p) x < speed t x := by
    rw [speed_join]
    exact mul_lt_of_lt_one_right (speed_pos _ _) hc
  exact ⟨_,rel_of_meet ht,(one_lt_div (speed_pos _ _)).mpr he'⟩

theorem Leader.fresh {x : ℕ} (h : Leader x) (hp : 0<x) : Fresh x := by
  by_contra hn
  obtain ⟨r,hr,h1⟩ := repeat_better hp hn
  exact h1.not_ge (h _ _ hr)

theorem chosen_unique {x a : ℕ} {r : ℚ} (hx : Chosen x) (ha : Chosen a)
    (h : Rel x a r) : r=1 ∧ x=a := by
  have h1 : r ≤ 1 := hx.2.1 a r h
  have h2 : r⁻¹ ≤ 1 := ha.2.1 x _ h.flip
  have he := le_antisymm h1 ((inv_le_one₀ h.pos).mp h2)
  subst r
  have hf := h.flip
  rw [inv_one] at hf
  exact ⟨rfl,le_antisymm (hx.2.2.2 a h) (ha.2.2.2 x hf)⟩

theorem defeated_iff_of (S : type_of% @select_ray) :
    Defeated ↔ ∀ x, 0<x → ¬Fresh x := by
  constructor
  · intro h x hp hx
    obtain ⟨a,_,_,_,_,ha,hl,_⟩ := S hp hx
    obtain ⟨b,r,hr,hg⟩ := h a ha
    exact hg.not_ge (hl b r hr)
  intro h x hp
  exact ⟨x,repeat_better hp (h x hp)⟩

theorem defeated_iff : Defeated ↔ ∀ x, 0<x → ¬Fresh x :=
  defeated_iff_of select_ray

theorem ray_root_of (S : type_of% @select_ray) :
    AllReachOne ↔ NoOtherCycle ∧ Defeated := by
  rw [defeated_iff_of S]
  constructor
  · intro u
    refine ⟨fun _ _ hp _ _ => short_of_all u hp,?_⟩
    intro x hp
    obtain ⟨t,ht⟩ := short_of_all u hp
    exact repeat_one ht
  rintro ⟨h1,h2⟩
  exact solve h1 (fun z hz => h2 z (by have := hz.1;omega))

theorem ray_root : AllReachOne ↔ NoOtherCycle ∧ Defeated :=
  ray_root_of select_ray

theorem close_of (E : type_of% @ray_root) (C : NoOtherCycle) (D : Defeated) :
    ∀ n : ℕ, 0<n → ∃ k : ℕ, orbit collatz k n = 1 :=
  E.mpr ⟨C,D⟩

end Coverage.Ray
