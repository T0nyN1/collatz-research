import Coverage.ApRefine
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

theorem ap_raise_of (R : type_of% @ap_refine) :
    ∀ {f : ℕ → ℝ} {x k m i : ℕ}, ApGood f (3^k*m) x →
      k ≤ i → ApGood f (3^i*m) x := by
  intro f x k m i h hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  have he := R h (by positivity : 0<3^j) 0
  rwa [mul_zero,add_zero,show 3^k*m*3^j=3^(k+j)*m by rw [pow_add];ring] at he

theorem ap_raise (h : ApGood f (3^k*m) x) (hi : k ≤ i) :
    ApGood f (3^i*m) x :=
  ap_raise_of ap_refine h hi

end
end Coverage.Shade
