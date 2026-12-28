import Coverage.ClockMass
import Coverage.ClockCube
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem sum_bound (g : ℕ → ℕ) (N : ℕ) :
    (∑ i ∈ range N, g i)^3 ≤
      (((range N).filter (fun n => g n≠0)).card)^2*(∑ i ∈ range N, (g i)^3) := by
  let s := (range N).filter (fun n => g n≠0)
  have hf : ∀ i ∈ s, 0≤g i := fun _ _ => Nat.zero_le _
  have he := pow_sum_le_card_mul_sum_pow hf 2
  have hu : ∑ i ∈ range N, g i = ∑ i ∈ s, g i := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    by_contra h
    exact hn (mem_filter.mpr ⟨hi,h⟩)
  rw [hu]
  simp only [Nat.cast_id] at he
  exact he.trans (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)))

theorem clock_support_of (M : type_of% @clock_mass) (C : type_of% @clock_cube) :
    ∀ {d p k e m : ℕ}, Odd d → Odd m → d*p=2^e*m → e<k → ∀ x,
    (2^k)^2 ≤ (3*k+1)*(hits (skewed d x p k) k)^2 := by
  intro d p k e m hd hm he hk x
  have h1 := M hd hm he hk x
  have h3 := C hd x p k
  have ht : (moment1 d x p k)^3 ≤ (hits (skewed d x p k) k)^2 * moment3 d x p k := by
    have eq : hits (skewed d x p k) k =
        ((range (2^k)).filter (fun n => weightGap d x p k n≠0)).card := by
      unfold hits
      congr 1
      ext i
      simp [skewed]
    rw [eq]
    exact sum_bound (weightGap d x p k) (2^k)
  have hu := ht.trans (Nat.mul_le_mul_left _ h3)
  apply (Nat.pow_le_pow_left h1 2).trans
  apply Nat.le_of_mul_le_mul_right _ (lt_of_lt_of_le (by positivity : 0<2^k) h1)
  convert hu using 1 <;> ring

theorem clock_support (hd : Odd d) (hm : Odd m) (he : d*p=2^e*m) (hk : e<k) (x : ℕ) :
    (2^k)^2 ≤ (3*k+1)*(hits (skewed d x p k) k)^2 :=
  clock_support_of clock_mass clock_cube hd hm he hk x

end
end Coverage.Shade
