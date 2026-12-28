import Coverage.ClockFlip
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem clock_earliest (k x : ℕ) :
    ∃ t, t≤k ∧ orbit T t x=orbit T k x ∧ Pay.OddSimple t x := by
  have h : ∃ t : ℕ, orbit T t x=orbit T k x := ⟨k,rfl⟩
  let t := Nat.find h
  have ht : orbit T t x=orbit T k x := Nat.find_spec h
  refine ⟨t,Nat.find_min' h (by rfl),ht,?_⟩
  intro i j hij hj _ he
  apply Nat.find_min h (m:=i+(t-j)) (show i+(t-j)<t by omega)
  rw [Coverage.orbit_join,he,←Coverage.orbit_join,Nat.add_sub_of_le hj.le,ht]

end
end Coverage.Shade
