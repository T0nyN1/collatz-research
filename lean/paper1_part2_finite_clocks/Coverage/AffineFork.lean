import Coverage.AffineFare
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

theorem fare_shift (k x d : ℕ) :
    clockWeight k (x+2^k*d)=clockWeight k x ∧ clockFare k (x+2^k*d)=clockFare k x := by
  obtain ⟨he,ho⟩ := FirstMerge.shift k x d
  unfold F at he
  have hw : clockWeight k (x+2^k*d) = clockWeight k x := by unfold clockWeight;rw [ho]
  refine ⟨hw,?_⟩
  unfold clockFare
  rw [hw,he]
  push_cast
  unfold clockWeight
  field_simp
  ring

theorem affine_fork_of (W : type_of% @affine_fare) (P : type_of% @clock_flip) :
    ∀ {d : ℕ}, Odd d → ∀ k x,
      clockWeight (k+1) x+clockWeight (k+1) (x+2^k*d)=8/3*clockWeight k x ∧
      clockFare (k+1) x+clockFare (k+1) (x+2^k*d)=2*clockFare k x+clockWeight k x/3 := by
  intro d hd k x
  obtain ⟨hw,hg⟩ := fare_shift k x d
  have hp := (P hd k x).2
  rw [(W k x).1,(W k x).2,(W k _).1,(W k (x+2^k*d)).2,hw,hg]
  split_ifs <;> first | omega | constructor <;> ring

theorem affine_fork (hd : Odd d) (k x : ℕ) :
    clockWeight (k+1) x+clockWeight (k+1) (x+2^k*d)=8/3*clockWeight k x ∧
    clockFare (k+1) x+clockFare (k+1) (x+2^k*d)=2*clockFare k x+clockWeight k x/3 :=
  affine_fork_of affine_fare clock_flip hd k x

end
end Coverage.Shade
