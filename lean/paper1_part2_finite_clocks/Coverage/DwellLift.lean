import Coverage.DwellPower
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem dwell_cancel (P : type_of% @dwell_power) (hj : 0<j) (hu : u=v+j)
    (he : 3^u ≡ 3^v [MOD 2^waitSpan j]) : False := by
  rw [hu,pow_add] at he
  have h1 : Nat.Coprime (2^waitSpan j) (3^v) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  exact P hj (Nat.ModEq.cancel_left_of_coprime h1 (by simpa using he))

def pairCong (d x p t L n : ℕ) :=
  orbit T t (d*n+x) ≡ orbit T t (d*(n+p)+x) [MOD 2^L]

theorem dwell_lift_of (P : type_of% @dwell_power) :
    ∀ {d x p n j t : ℕ}, Odd d → 0<j → weightGap d x p t n=j →
    pairCong d x p t (waitSpan j) n → ¬pairCong d x p t (waitSpan j) (n+2^t) := by
  intro d x p n j t hd hj hg h1 h2
  unfold pairCong at h1 h2
  have hA := (FirstMerge.shift t (d*n+x) d).1
  have hB := (FirstMerge.shift t (d*(n+p)+x) d).1
  unfold F at hA hB
  rw [show d*(n+2^t)+x=d*n+x+2^t*d by ring,
    show d*(n+2^t+p)+x=d*(n+p)+x+2^t*d by ring,hA,hB] at h2
  have h3 := h1.add_left_cancel h2
  have h4 := Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_left.mpr hd).pow_left (waitSpan j)) h3
  unfold weightGap Pay.width at hg
  rcases le_total (odds t (d*n+x)) (odds t (d*(n+p)+x)) with h|h
  · exact dwell_cancel P hj (by omega) h4.symm
  exact dwell_cancel P hj (by omega) h4

theorem dwell_lift (hd : Odd d) (hj : 0<j) (hg : weightGap d x p t n=j)
    (h1 : pairCong d x p t (waitSpan j) n) :
    ¬pairCong d x p t (waitSpan j) (n+2^t) :=
  dwell_lift_of dwell_power hd hj hg h1

end
end Coverage.Shade
