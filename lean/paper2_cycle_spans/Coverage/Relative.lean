import Collatz.Basic.Defs
import Coverage.Shift
import Coverage.Words
import FirstMerge.Branch
import InverseBudget
import InverseOpt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
-- T289 (audit copy): import block pruned; removed: Coverage.OptimalK
namespace Coverage.Ray
open Collatz InverseBudget InverseOpt FirstMerge

def speed (t x : ℕ) : ℚ := G (odds t x) t

/-- A single multiplier compares two prefixes with a common endpoint. -/
def Rel (x a : ℕ) (r : ℚ) : Prop :=
  ∃ t s : ℕ, F s a = F t x ∧ r * speed t x = speed s a

def Leader (x : ℕ) := ∀ a : ℕ, ∀ r : ℚ, Rel x a r → r ≤ 1

def Isolated (x : ℕ) :=
  ∃ c : ℚ, 0 < c ∧ c < 1 ∧ ∀ a : ℕ, ∀ r : ℚ, Rel x a r → r < 1 → r ≤ c

def Defeated := ∀ x : ℕ, 0<x → ∃ a : ℕ, ∃ r : ℚ, Rel x a r ∧ 1 < r

theorem speed_pos (t x : ℕ) : 0 < speed t x := G_pos _ _
@[simp] theorem speed_zero (x : ℕ) : speed 0 x = 1 := by simp [speed,G,odds]

theorem speed_join (i j x : ℕ) : speed (i+j) x = speed i x * speed j (F i x) := by
  simp only [speed,G,odds_join,F,pow_add]
  ring

variable {x a b : ℕ} {r s : ℚ}

theorem rel_id (x : ℕ) : Rel x x 1 := ⟨0,0,rfl,one_mul _⟩

theorem Rel.pos (h : Rel x a r) : 0 < r := by
  obtain ⟨i,j,_,he⟩ := h
  exact pos_of_mul_pos_left (he.symm ▸ speed_pos j a) (speed_pos i x).le

theorem Rel.flip (h : Rel x a r) : Rel a x r⁻¹ := by
  have hr := h.pos.ne'
  obtain ⟨i,j,hf,he⟩ := h
  exact ⟨j,i,hf.symm,by rw [←he,inv_mul_cancel_left₀ hr]⟩

theorem extend {i j : ℕ} (h : F j a = F i x) (he : r*speed i x = speed j a) (d : ℕ) :
    F (j+d) a = F (i+d) x ∧ r*speed (i+d) x = speed (j+d) a := by
  refine ⟨follow h d,?_⟩
  rw [speed_join,speed_join j,h,←mul_assoc,he]

theorem Rel.comp (h : Rel x a r) (g : Rel a b s) : Rel x b (s*r) := by
  obtain ⟨i,j,hf,he⟩ := h
  obtain ⟨l,m,gf,ge⟩ := g
  obtain ⟨hu,ht⟩ := extend hf he l
  obtain ⟨gu,gt⟩ := extend gf ge j
  rw [Nat.add_comm l j] at gu gt
  exact ⟨i+l,m+j,gu.trans hu,by rw [mul_assoc,ht,gt]⟩

theorem Rel.one (h : Rel x x r) (hx : Fresh x) : r=1 := by
  obtain ⟨i,j,hf,he⟩ := h
  rw [hx hf] at he
  exact mul_right_cancel₀ (speed_pos i x).ne' (he.trans (one_mul _).symm)

theorem relative {x a : ℕ} {r s : ℚ} (hx : Fresh x)
    (h : Rel x a r) (g : Rel x a s) : r=s := by
  have he := (h.comp g.flip).one hx
  exact (inv_mul_eq_one₀ g.pos.ne').mp he |>.symm

theorem Rel.fresh (h : Rel x a r) (hx : Fresh x) : Fresh a := by
  obtain ⟨i,j,hf,_⟩ := h
  intro u v he
  have h1 : F (i+u) x = F (i+v) x := by
    rw [addF,addF i,←hf,←addF,←addF,Nat.add_comm j u,Nat.add_comm j v]
    exact follow he j
  exact Nat.add_left_cancel (hx h1)

end Coverage.Ray
