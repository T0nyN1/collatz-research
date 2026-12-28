import Coverage.StopStep
import Coverage.StopReset
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable (w : StopWalk d x p s a)

theorem stop_total_of (S : type_of% @stop_step) :
    ∀ {d x p k a t s L : ℕ}, ∀ w : StopWalk d x p s a, Odd d → s≤t → t+L≤k →
      stopSum w k (t+L)=stopSum w k t ∧
      stopCube w k (t+L)≤stopCube w k t+3*L*stopSum w k t ∧
      ∀ j, 2*stopOver w k (t+L) j=2*stopOver w k t j+
        ∑ i ∈ range L,stopMoves w k (t+i) j := by
  intro d x p k a t s L w hd ht hk
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨hs,hc,hm⟩ := S w hd (by omega : s≤t+L) (by omega : t+L<k)
    obtain ⟨h1,h2,h3⟩ := ih (by omega)
    rw [←Nat.add_assoc]
    refine ⟨hs.trans h1,?_,?_⟩
    · rw [h1] at hc
      linarith only [hc,h2]
    intro j
    rw [hm,h3,sum_range_succ,add_assoc]

theorem stop_total (hd : Odd d) (ht : s≤t) (hk : t+L≤k) :
    stopSum w k (t+L)=stopSum w k t ∧
    stopCube w k (t+L)≤stopCube w k t+3*L*stopSum w k t ∧
    ∀ j, 2*stopOver w k (t+L) j=2*stopOver w k t j+
      ∑ i ∈ range L,stopMoves w k (t+i) j :=
  stop_total_of stop_step w hd ht hk

theorem stop_more (T0 : type_of% @stop_total) (hd : Odd d) (ht : s≤t)
    (hu : t≤u) (hk : u≤k) (j : ℕ) :
    stopOver w k t j≤stopOver w k u j := by
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le hu
  have h := (T0 w hd ht hk).2.2 j
  omega

theorem stopOver_le (k t j : ℕ) : stopOver w k t j≤stopSum w k t :=
  sum_le_sum (fun _ _ => Nat.sub_le _ _)

end
end Coverage.Shade
