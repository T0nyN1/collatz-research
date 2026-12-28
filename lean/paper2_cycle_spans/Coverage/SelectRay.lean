import Coverage.FiniteScore
namespace Coverage.Ray
open Collatz InverseBudget InverseOpt FirstMerge Finset

def Chosen (x : ℕ) :=
  0<x ∧ Leader x ∧ Isolated x ∧ ∀ a, Rel x a 1 → x ≤ a

theorem hole (S : Finset (ℕ × ℚ)) :
    ∃ c : ℚ, 1/2 ≤ c ∧ c < 1 ∧ ∀ p ∈ S, p.2 < 1 → p.2 ≤ c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1/2,le_rfl,by norm_num,by simp⟩
  | @insert p S _ ih =>
    obtain ⟨c,h1,h2,h3⟩ := ih
    by_cases hp : p.2 < 1
    · refine ⟨max c p.2,h1.trans (le_max_left _ _),max_lt h2 hp,?_⟩
      intro q hq h
      rcases mem_insert.mp hq with rfl|h'
      · exact le_max_right _ _
      exact (h3 q h' h).trans (le_max_left _ _)
    refine ⟨c,h1,h2,?_⟩
    intro q hq h
    rcases mem_insert.mp hq with rfl|h'
    · exact (hp h).elim
    exact h3 q h' h

theorem isolated (H : type_of% @finite_score) {x : ℕ} (hp : 0<x) (hx : Fresh x) :
    Isolated x := by
  obtain ⟨S,_,hS,_⟩ := H hp hx (by norm_num : (0:ℚ)<1/2)
  obtain ⟨c,hc,h1,h2⟩ := hole S
  refine ⟨c,lt_of_lt_of_le (by norm_num) hc,h1,?_⟩
  intro a r h hr
  rcases le_total r (1/2) with hs|hs
  · exact hs.trans hc
  exact h2 (a,r) ((hS _).mpr ⟨hs,h⟩) hr

theorem choose_best (S : Finset (ℕ × ℚ)) (hs : S.Nonempty) :
    ∃ p ∈ S, (∀ q ∈ S, q.2 ≤ p.2) ∧ (∀ q ∈ S, q.2=p.2 → p.1 ≤ q.1) := by
  obtain ⟨p,hp,he⟩ := exists_max_image S Prod.snd hs
  let U := S.filter (fun q => q.2=p.2)
  have hu : U.Nonempty := ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨u,hu',hl⟩ := exists_min_image U Prod.fst hu
  obtain ⟨ha,hb⟩ := mem_filter.mp hu'
  refine ⟨u,ha,fun q hq => (he q hq).trans hb.ge,?_⟩
  exact fun q hq e => hl q (mem_filter.mpr ⟨hq,e.trans hb⟩)

theorem select_ray_of (H : type_of% @finite_score) :
    ∀ {x : ℕ}, 0<x → Fresh x →
      ∃ (a : ℕ) (r : ℚ), Rel x a r ∧ 1 ≤ r ∧ 100*a < 191*x ∧ Chosen a := by
  intro x hp hx
  obtain ⟨S,_,hS,_,hsmall⟩ := H hp hx (by norm_num : (0:ℚ)<1)
  have hs : S.Nonempty := ⟨(x,1),(hS _).mpr ⟨le_rfl,rel_id _⟩⟩
  obtain ⟨⟨a,r⟩,ha,hmax,hmin⟩ := choose_best S hs
  obtain ⟨hr,h⟩ : 1≤r ∧ Rel x a r := (hS _).mp ha
  have hp' := h.positive_start hp hx
  have hx' := h.fresh hx
  have hb : 100*r*a < 191*x := hsmall _ ha
  have hba : (100:ℚ)*a < 191*x := by
    linarith only [hb,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℚ) a)]
  refine ⟨a,r,h,hr,by exact_mod_cast hba,hp',?_,isolated H hp' hx',?_⟩
  · intro b q hq
    by_contra! hgt
    have hhigh := lt_mul_of_one_lt_left h.pos hgt
    have hmem := (hS (b,q*r)).mpr ⟨hr.trans hhigh.le,h.comp hq⟩
    exact hhigh.not_ge (hmax _ hmem)
  intro b hq
  have hb' := h.comp hq
  rw [one_mul] at hb'
  exact hmin (b,r) ((hS _).mpr ⟨hr,hb'⟩) rfl

/-- One fixed start works for every forward prefix, with one strict gap. -/
theorem select_ray {x : ℕ} (hp : 0<x) (hx : Fresh x) :
    ∃ (a : ℕ) (r : ℚ), Rel x a r ∧ 1 ≤ r ∧ 100*a < 191*x ∧ Chosen a :=
  select_ray_of finite_score hp hx
end Coverage.Ray
