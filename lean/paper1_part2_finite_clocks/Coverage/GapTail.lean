import Coverage.GapHolder
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem gap_tail_of (I : type_of% @gap_iter) (U : type_of% @gap_unit)
    (B : type_of% @gap_holder) :
    ∀ {d p k e m u r : ℕ}, Odd d → Odd u → d*p=2^e*u → 0<r → m≤r →
    e+1+m*(96*r^2)≤k → ∀ x,
    (2^k)^2 ≤ 64^m*(3*k+1)*(hits (skewed d x p (k+m*r)) k)^2 := by
  intro d p k e m u r hd hu he hr hm hk x
  let w := beginWalk d x p (e+1)
  obtain ⟨h0,h1⟩ := U hd hu he (by omega : e<k) x
  have h2 : 2^k≤4^m*stopOver w k k (m*r) := h0.symm.le.trans (I w hd hr hm hk le_rfl)
  have h3 := Nat.pow_le_pow_left h2 3
  rw [mul_pow,←pow_mul 4,mul_comm m,pow_mul 4,show (4:ℕ)^3=64 by decide] at h3
  have h4 := (B w (by omega : e+1≤k) (m*r)).trans (Nat.mul_le_mul_left _ h1)
  have h5 := h3.trans (Nat.mul_le_mul_left _ h4)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^k)
  convert h5 using 1 <;> ring

theorem gap_tail (hd : Odd d) (hu : Odd u) (he : d*p=2^e*u) (hr : 0<r) (hm : m≤r)
    (hk : e+1+m*(96*r^2)≤k) (x : ℕ) :
    (2^k)^2 ≤ 64^m*(3*k+1)*(hits (skewed d x p (k+m*r)) k)^2 :=
  gap_tail_of gap_iter gap_unit gap_holder hd hu he hr hm hk x

end
end Coverage.Shade
