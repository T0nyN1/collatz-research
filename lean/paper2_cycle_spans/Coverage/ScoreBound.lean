import Coverage.Relative
import Coverage.Charge
import Coverage.DropTable
import Coverage.Layer
import Coverage.LowCheck
import Coverage.Trim
import Coverage.ZeroDefect
import FirstMerge.Goal
-- T289 (audit copy): import block pruned; removed: 
namespace Coverage.Ray
open Collatz InverseBudget InverseOpt FirstMerge InverseBarrier Finset
open Pay

variable {x a : ℕ} {r : ℚ}

theorem fresh_bad (hp : 0<x) (hx : Fresh x) : Bad x :=
  ⟨hp,fun t he => repeat_one (t:=t) he hx⟩

theorem Rel.positive_start (h : Rel x a r) (hp : 0<x) (hx : Fresh x) : 0<a := by
  obtain ⟨i,j,hf,_⟩ := h
  exact (bad_back (t:=j) (x:=a) (by change Bad (F j a);rw [hf];exact (fresh_bad hp hx).along i)).1

theorem score_bound (R : type_of% @Pay.ratio) (C : type_of% @low_check)
    (hp : 0<x) (hx : Fresh x) (h : Rel x a r) : 100*r*a < 191*x := by
  obtain ⟨t,s,hf,he⟩ := h
  have hh : High t x := fun i _ => low_floor C ((fresh_bad hp hx).along i)
  have hs : Simple t x := hx.injOn
  have hg := competing_of R hp hh (oddSimple_of_simple hs) hf
  have hq : (100:ℚ)*2^t*3^odds s a*a < 191*2^s*3^odds t x*x := by exact_mod_cast hg
  rw [←eq_div_iff (speed_pos t x).ne'] at he
  rw [he,speed,speed,G,G]
  field_simp
  linarith only [hq]

noncomputable section
open Classical
def value (x a : ℕ) : ℚ := if h : ∃ r, Rel x a r then h.choose else 0

theorem Rel.value_eq (u : type_of% @relative) (hx : Fresh x) (h : Rel x a r) :
    value x a = r := by
  have he : ∃ r, Rel x a r := ⟨r,h⟩
  rw [value,dite_eq_left he]
  exact u hx he.choose_spec h

def Above (x : ℕ) (c : ℚ) (p : ℕ × ℚ) := c ≤ p.2 ∧ Rel x p.1 p.2

theorem score_set (u : type_of% @relative) (R : type_of% @Pay.ratio)
    (C : type_of% @low_check) (hp : 0<x) (hx : Fresh x) {c : ℚ} (hc : 0<c) :
    ∃ S : Finset (ℕ × ℚ), ∀ p, p ∈ S ↔ Above x c p := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((191:ℚ)*x/(100*c))
  rw [div_lt_iff₀ (by positivity)] at hN
  let f := fun a => (a,value x a)
  refine ⟨((range N).image f).filter (Above x c),?_⟩
  rintro ⟨a,r⟩
  constructor
  · exact fun h => (mem_filter.mp h).2
  intro h
  have h1 := h.2
  have h2 := score_bound R C hp hx h1
  have h3 : c ≤ r := h.1
  have h4 : (a:ℚ)<N := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ 100*c)
    change 100*r*a < 191*x at h2
    linarith only [h2,hN,mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℚ) a)]
  exact mem_filter.mpr ⟨mem_image.mpr ⟨a,mem_range.mpr (by exact_mod_cast h4),
    Prod.ext rfl (h1.value_eq u hx)⟩,h⟩

end
end Coverage.Ray
