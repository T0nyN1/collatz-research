import Coverage.ClockBalance
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem clock_twin_of (F0 : type_of% @clock_flip) (B : type_of% @clock_balance) :
    ∀ {d : ℕ}, Odd d → ∀ x p k n,
      momentIneq (weightGap d x p k n) (weightGap d x p (k+1) n)
        (weightGap d x p (k+1) (2^k+n)) := by
  intro d hd x p k n
  obtain ⟨e1,g1⟩ := F0 hd k (d*n+x)
  obtain ⟨e2,g2⟩ := F0 hd k (d*(n+p)+x)
  unfold weightGap
  rw [show d*(2^k+n)+x=d*n+x+2^k*d by ring,
    show d*(2^k+n+p)+x=d*(n+p)+x+2^k*d by ring]
  simp only [step_count,e1,e2]
  exact B (by omega) (by omega)

theorem clock_twin (hd : Odd d) (x p k n : ℕ) :
    momentIneq (weightGap d x p k n) (weightGap d x p (k+1) n)
      (weightGap d x p (k+1) (2^k+n)) :=
  clock_twin_of clock_flip clock_balance hd x p k n

end
end Coverage.Shade
