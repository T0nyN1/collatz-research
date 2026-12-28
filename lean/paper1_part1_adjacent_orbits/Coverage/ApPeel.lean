import Coverage.ApEven
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_peel_of (E : type_of% @ap_even) :
    ∀ {f : ℕ → ℝ} {d x : ℕ}, Preserved f → 0<d → ApGood f d x →
    ∃ q y, Odd q ∧ ApGood f q y := by
  intro f d x hf hd h
  obtain ⟨k,b,hb,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  clear hd
  induction k generalizing b x with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact ⟨_,_,hb,h⟩
  | succ k ih =>
    rw [show 2^(k+1)*b=2^k*b*2 by ring] at h
    by_cases he : x%2=0
    · exact ih _ hb ((E hf h).1 (x/2) (by omega))
    have ha := (E hf h).2 (x/2) (by omega)
    rw [show 3*(2^k*b)=2^k*(3*b) by ring] at ha
    exact ih _ ((show Odd (3:ℕ) by decide).mul hb) ha

theorem ap_peel (hf : Preserved f) (hd : 0<d) (h : ApGood f d x) :
    ∃ q y, Odd q ∧ ApGood f q y := ap_peel_of ap_even hf hd h

end
end Coverage.Shade
