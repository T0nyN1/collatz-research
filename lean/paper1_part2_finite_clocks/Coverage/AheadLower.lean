import Coverage.AheadOdd
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem ahead_lower_of (O : type_of% @ahead_odd) (P : type_of% @clock_peel) :
    ∀ {d p k m r : ℕ}, 0<d → 0<p → 8192≤k → 3^k*p≤4^k → 0<r → m≤r →
    192*m*r^2≤k → ∀ x,
    (2^k)^2 ≤ 4*(64^m*(3*k+1))*(hits (late d x p (k+m*r)) k)^2 := by
  intro d p k m r hd hp hk hq hr hm hl x
  obtain ⟨a,b,ha,_,hg⟩ := P hd x
  have h := O ha hp hk hq hr hm hl b
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hits_bound _ _ (hg p _) k) _))

theorem ahead_lower (hd : 0<d) (hp : 0<p) (hk : 8192≤k) (hq : 3^k*p≤4^k)
    (hr : 0<r) (hm : m≤r) (hl : 192*m*r^2≤k) (x : ℕ) :
    (2^k)^2 ≤ 4*(64^m*(3*k+1))*(hits (late d x p (k+m*r)) k)^2 :=
  ahead_lower_of ahead_odd clock_peel hd hp hk hq hr hm hl x

end
end Coverage.Shade
