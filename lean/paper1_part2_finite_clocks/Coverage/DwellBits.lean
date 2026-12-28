import Coverage.ClockFlip
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem dwell_bits_of (P : type_of% @clock_flip) :
    ∀ {a b L : ℕ}, (∀ i<L, orbit T i a%2=orbit T i b%2) → a ≡ b [MOD 2^L] := by
  have aux {a b L : ℕ} (hb : a<b) (he : ∀ i<L, orbit T i a%2=orbit T i b%2) :
      a ≡ b [MOD 2^L] := by
    obtain ⟨e,w,hw,hd⟩ := Nat.exists_eq_two_pow_mul_odd (show b-a≠0 by omega)
    by_cases h : L≤e
    · rw [Nat.modEq_iff_dvd' hb.le,hd]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _
    have hu := (P hw e a).2
    rw [show a+2^e*w=b by omega,he e (by omega)] at hu
    omega
  intro a b L he
  rcases lt_trichotomy a b with ht|ht|ht
  · exact aux ht he
  · rw [ht]
  exact (aux ht (fun i hi => (he i hi).symm)).symm

theorem dwell_bits (he : ∀ i<L, orbit T i a%2=orbit T i b%2) :
    a ≡ b [MOD 2^L] :=
  dwell_bits_of clock_flip he

end
end Coverage.Shade
