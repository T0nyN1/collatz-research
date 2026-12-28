import Coverage.GapIter
import Coverage.ClockSeed
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

def beginWalk (d x p s : ℕ) : StopWalk d x p s 0 :=
  ⟨fun _ => True,fun _ => Iff.rfl⟩

theorem gap_unit_of (P : type_of% @clock_seed) (T0 : type_of% @stop_total) :
    ∀ {d p k e u : ℕ}, Odd d → Odd u → d*p=2^e*u → e<k → ∀ x,
    stopSum (beginWalk d x p (e+1)) k (e+1)=2^k ∧
    stopCube (beginWalk d x p (e+1)) k k≤(3*k+1)*2^k := by
  intro d p k e u hd hu he hk x
  let w := beginWalk d x p (e+1)
  have h0 (n : ℕ) : atStop w (e+1) n=1 := by
    rw [stop_start w,ite_eq_left (show w.gate n from trivial),P hu he]
  have h1 : stopSum w k (e+1)=2^k := by simp [stopSum,h0]
  have h2 : stopCube w k (e+1)=2^k := by simp [stopCube,h0]
  refine ⟨h1,?_⟩
  have h3 := (T0 w hd (le_refl _) (Nat.add_sub_of_le hk).le).2.1
  rw [Nat.add_sub_of_le hk,h1,h2] at h3
  apply h3.trans
  rw [add_mul,one_mul,add_comm]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _

theorem gap_unit (hd : Odd d) (hu : Odd u) (he : d*p=2^e*u) (hk : e<k) (x : ℕ) :
    stopSum (beginWalk d x p (e+1)) k (e+1)=2^k ∧
    stopCube (beginWalk d x p (e+1)) k k≤(3*k+1)*2^k :=
  gap_unit_of clock_seed stop_total hd hu he hk x

end
end Coverage.Shade
