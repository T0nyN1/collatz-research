import Coverage.StopSeed
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem stop_reset_of (H : type_of% @stop_seed) :
    ∀ {d x p t s : ℕ}, ∀ w : StopWalk d x p s 0, s≤t →
    ∀ a, ∃ y : StopWalk d x p t a,
      (∀ n, atStop y t n=atStop w t n-a) ∧
      (∀ u, t≤u → ∀ n, atStop y u n≤atStop w u n-a) := by
  intro d x p t s w ht a
  let y : StopWalk d x p t a := ⟨fun n => 0<atStop w t n,fun n => by
    rw [(H w).2.2.2 t ht n]⟩
  have he (n : ℕ) : atStop y t n=atStop w t n-a := by
    rw [(H y).1]
    by_cases hv : 0<atStop w t n
    · rw [ite_eq_left (show y.gate n from hv),(H w).2.1 t ht _ hv,zero_add]
    rw [ite_eq_right (show ¬y.gate n from hv)]
    omega
  refine ⟨y,he,?_⟩
  intro u hu n
  induction u, hu using Nat.le_induction with
  | base => exact (he n).le
  | succ u hu ih =>
    rw [(H y).2.2.1 _ hu,(H w).2.2.1 _ (ht.trans hu)]
    split_ifs <;> omega

theorem stop_reset (w : StopWalk d x p s 0) (ht : s≤t) (a : ℕ) :
    ∃ y : StopWalk d x p t a,
      (∀ n, atStop y t n=atStop w t n-a) ∧
      (∀ u, t≤u → ∀ n, atStop y u n≤atStop w u n-a) :=
  stop_reset_of stop_seed w ht a

end
end Coverage.Shade
