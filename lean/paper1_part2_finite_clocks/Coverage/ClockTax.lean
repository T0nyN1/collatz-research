import Coverage.ClockFlip
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

def evenTax (k x : ℕ) := 2^(k-odds k x)
def clockScale (j : ℕ) := 166+80*j
def priceAt (d p j : ℕ) := (3+d*p)*2^(21*clockScale j)
def costPair (d x p k n : ℕ) := evenTax k (d*n+x)+evenTax k (d*(n+p)+x)

theorem tax_one (k x : ℕ) : 1≤evenTax k x := Nat.one_le_pow _ _ (by decide)

theorem tax_step (k x : ℕ) :
    evenTax (k+1) x = if orbit T k x%2=0 then 2*evenTax k x else evenTax k x := by
  unfold evenTax
  rw [step_count]
  have ho := Coverage.odds_time k x
  split
  · rw [show k+1-(odds k x+orbit T k x%2)=k-odds k x+1 by omega,pow_succ']
  rw [show k+1-(odds k x+orbit T k x%2)=k-odds k x by omega]

theorem clock_tax_of (F0 : type_of% @clock_flip) :
    ∀ {d : ℕ}, Odd d → ∀ k x, evenTax (k+1) x+evenTax (k+1) (x+2^k*d) =
      3*evenTax k x := by
  intro d hd k x
  obtain ⟨he,hp⟩ := F0 hd k x
  rw [tax_step,tax_step]
  unfold evenTax
  rw [he]
  split_ifs <;> omega

theorem clock_tax (hd : Odd d) (k x : ℕ) :
    evenTax (k+1) x+evenTax (k+1) (x+2^k*d) = 3*evenTax k x :=
  clock_tax_of clock_flip hd k x

end
end Coverage.Shade
