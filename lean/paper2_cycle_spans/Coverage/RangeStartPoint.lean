import Coverage.RangeExit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem range_nonzero_three {x : ℕ} (ho : x%2=1) (t : ℕ) : F (t+1) x%3≠0 := by
  induction t with
  | zero =>
    change T x%3≠0
    unfold T
    split <;> omega
  | succ t ih =>
    rw [addF (t+1) 1]
    change T (F (t+1) x)%3≠0
    generalize F (t+1) x=z at *
    unfold T
    split <;> omega

theorem range_ne {x : ℕ} (hx : 0<x) (ho : x%2=1) (t : ℕ) : F t x≠3*x := by
  cases t with
  | zero => change x≠3*x;exact ne_of_lt (by linarith only [hx])
  | succ t => have := range_nonzero_three ho t;omega

theorem range_start_point_of (E : type_of% @range_exit)
    {x h : ℕ} (hx : 1<x) (hh : x≤3^h) :
    (∃ a, 0<a ∧ a<x ∧ ∃ i≤2*(h+2^h)+1, ∃ j≤1, F i x=F j a) ∨
    ∃ i≤2*(h+2^h), F i x%2=1 ∧ 3*x<F i x := by
  by_cases ho : x%2=1
  · rcases E hx hh (by omega : 0<x) ho with h|⟨i,hi,hd,he⟩
    · exact Or.inl h
    exact Or.inr ⟨i,hi,hd,lt_of_le_of_ne he (range_ne (by omega) ho i).symm⟩
  left
  refine ⟨x/2,by omega,by omega,1,by omega,0,by decide,?_⟩
  change T x=x/2
  unfold T;split <;>omega

theorem range_start_point
    {x h : ℕ} (hx : 1<x) (hh : x≤3^h) :
    (∃ a, 0<a ∧ a<x ∧ ∃ i≤2*(h+2^h)+1, ∃ j≤1, F i x=F j a) ∨
    ∃ i≤2*(h+2^h), F i x%2=1 ∧ 3*x<F i x :=
  range_start_point_of range_exit hx hh
end
end Coverage.Direct
