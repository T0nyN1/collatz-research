import Coverage.CrossScale
import Coverage.ThirdLeast
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem third_order_step {u v a b x : ℕ} (hx : x≤v) (hy : u<3*x)
    (h : 2^b*v<2^a*u) : 2^b*(3*v+1)<2^a*(3*u+1) := by
  by_cases he : b≤a
  · have ht : (2:ℕ)^b≤2^a := Nat.pow_le_pow_right (by decide) he
    linarith
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (show a<b by omega)
  rw [hk,add_assoc,pow_add,mul_assoc] at h ⊢
  have hn := (Nat.mul_lt_mul_left (by positivity)).mp h
  apply (Nat.mul_lt_mul_left (by positivity)).mpr
  by_cases ho : k=0
  · subst k
    norm_num at hn ⊢
    omega
  have ht : 4≤(2:ℕ)^(k+1) := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (by omega : 2≤k+1)
  have hh := Nat.mul_le_mul ht hx
  omega

theorem third_order_of (C : type_of% @cross_scale)
    {x p q u v a : ℕ} (hx : LeastBad x) (hb : ThirdBound x) (l : ArcLoop x p q)
    (h : crossZ x v < 2^a*crossZ x u) (n : ℕ) :
    crossZ x (v+n) < 2^a*crossZ x (u+n) := by
  have d := C l
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Nat.add_succ,d.step]
    unfold crossZ at ih ⊢
    rw [←mul_assoc,←pow_add] at ih
    have ho := third_order_step (show x≤arcOdd x (v+n) from hx.2 _ (hx.1.along _)) (hb (u+n)) ih
    rw [pow_add] at ho
    linarith only [ho]

theorem third_order {x p q u v a : ℕ} (hx : LeastBad x) (hb : ThirdBound x) (l : ArcLoop x p q)
    (h : crossZ x v < 2^a*crossZ x u) (n : ℕ) :
    crossZ x (v+n) < 2^a*crossZ x (u+n) :=
  third_order_of cross_scale hx hb l h n
end
end Coverage.Direct
