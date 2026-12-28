import Coverage.ShadeRadix
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def Preserved (f : ℕ → ℝ) := ∀ n, f (T n)=f n
def stake (f : ℕ → ℝ) (n : ℕ) : ℝ := (credit n:ℝ)*charge corePower f n
def third (v : ℕ → ℝ) (y : ℕ) : ℝ := if y%3=2 then v ((2*y-1)/3) else 0

theorem stake_nn (f : ℕ → ℝ) (n : ℕ) : 0≤stake f n :=
  mul_nonneg (Nat.cast_nonneg _) (charge_nn _ _ _)

theorem stake_piece {x y : ℕ} {a : ℝ} (he : f x=f y)
    (h : a*toll corePower x ≤ 1000000*toll corePower y) :
    (a*credit x)*charge corePower f y≤1000000*stake f x := by
  have hx := toll_pos corePower x
  have hy := toll_pos corePower y
  unfold stake charge
  rw [he]
  field_simp
  have hm := mul_le_mul_of_nonneg_right h
    (mul_nonneg (Nat.cast_nonneg (credit x) (α:=ℝ)) (abs_nonneg (f y)))
  linarith

theorem shade_edge_of (L : type_of% @shade_ledger) (R : type_of% @shade_radix) :
    ∀ {f : ℕ → ℝ}, Preserved f → ∀ y,
      1000900*stake f y ≤ 1000000*(stake f (2*y)+third (stake f) y) := by
  intro f hf y
  have ev : f (2*y)=f y := by rw [←hf (2*y),show T (2*y)=y by unfold T;split <;> omega]
  have h0 := stake_piece ev (R y).1
  have hm := (L y).2
  unfold collected at hm
  unfold third
  split_ifs at hm ⊢ with h
  · have ho : f ((2*y-1)/3)=f y := by
      rw [←hf ((2*y-1)/3),show T ((2*y-1)/3)=y by unfold T;split <;> omega]
    have h1 := stake_piece ho ((R y).2 h)
    have ht : 1000900*(credit y:ℝ) ≤
        574349*credit (2*y)+1383161*(credit ((2*y-1)/3):ℝ) := by exact_mod_cast hm
    have hx := mul_le_mul_of_nonneg_right ht (charge_nn corePower f y)
    rw [mul_assoc] at hx
    change 1000900*((credit y:ℝ)*charge corePower f y) ≤ _
    linarith
  · have ht : 1000900*(credit y:ℝ) ≤ 574349*credit (2*y)+0 := by exact_mod_cast hm
    have hx := mul_le_mul_of_nonneg_right ht (charge_nn corePower f y)
    change 1000900*((credit y:ℝ)*charge corePower f y) ≤ _
    linarith

theorem shade_edge (hf : Preserved f) (y : ℕ) :
    1000900*stake f y ≤ 1000000*(stake f (2*y)+third (stake f) y) :=
  shade_edge_of shade_ledger shade_radix hf y

end
end Coverage.Shade
