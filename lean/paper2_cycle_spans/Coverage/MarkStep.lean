import Coverage.ScoreBound
namespace Coverage.Mark
open Collatz InverseBudget InverseOpt FirstMerge Ray
noncomputable section

def cap (x : ℕ) : ℝ := if x%9=2 ∨ x%9=8 then 13 else 23/3

def gain (t x : ℕ) : ℝ := (speed t x:ℝ)
def lift (t x : ℕ) (v : ℝ) := 3*(F t x:ℝ) - gain t x * (3*x-v)

def Tag (x : ℕ) (v : ℝ) :=
  x%3≠0 ∧ v ≤ cap x ∧ ∀ j, 0<j → cap (F j x) < lift j x v

def Meet (x : ℕ) (v : ℝ) (t a : ℕ) (w : ℝ) (s : ℕ) :=
  F t x=F s a ∧ lift t x v=lift s a w

theorem gain_pos (t x : ℕ) : 0 < gain t x := by
  unfold gain
  exact_mod_cast speed_pos t x

@[simp] theorem gain_zero (x : ℕ) : gain 0 x = 1 := by simp [gain]
@[simp] theorem lift_zero (x : ℕ) (v : ℝ) : lift 0 x v = v := by
  rw [lift,gain_zero,show F 0 x=x from rfl];ring

theorem gain_eq (t x : ℕ) : gain t x = 3^odds t x / (2:ℝ)^t := by
  simp [gain,speed,G]

theorem gain_join (i j x : ℕ) : gain (i+j) x=gain i x * gain j (F i x) := by
  simp [gain,speed_join]

theorem lift_join (i j x : ℕ) (v : ℝ) :
    lift (i+j) x v = lift j (F i x) (lift i x v) := by
  rw [lift,addF,gain_join,lift,lift];ring

theorem lift_faithful (t x : ℕ) : StrictMono (lift t x) := by
  intro v w h
  unfold lift
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_left h _) (gain_pos _ _)) _

theorem lift_surj (t x : ℕ) : Function.Surjective (lift t x) := by
  intro u
  refine ⟨3*x-(3*(F t x:ℝ)-u)/gain t x,?_⟩
  rw [lift,sub_sub_cancel,mul_div_cancel₀ _ (gain_pos _ _).ne',sub_sub_cancel]

theorem single (x : ℕ) (v : ℝ) :
    lift 1 x v = if x%2=0 then v/2 else 3*(v+1)/2 := by
  rw [lift,gain_eq,show F 1 x=T x from rfl,show odds 1 x=x%2 by simp [odds]]
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · have ht : 2*(T x:ℝ)=x := by exact_mod_cast (show 2*T x=x by unfold T;split <;>omega)
    simp [h];linarith
  have ht : 2*(T x:ℝ)=3*x+1 := by exact_mod_cast (show 2*T x=3*x+1 by unfold T;split <;>omega)
  simp [h];linarith

theorem mark_step (t x : ℕ) (v : ℝ) :
    lift (t+1) x v =
    if F t x%2=0 then lift t x v/2 else 3*(lift t x v+1)/2 := by
  rw [lift_join,single]
end
end Coverage.Mark
