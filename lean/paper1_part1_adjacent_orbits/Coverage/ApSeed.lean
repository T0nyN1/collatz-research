import Coverage.ApSpin
import Coverage.ApDouble
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

theorem ap_seed_of (S : type_of% @ap_spin) (D : type_of% @ap_double) (M : type_of% @ap_move) :
    ∀ {f : ℕ → ℝ} {x y k m : ℕ}, Preserved f → Odd m → ¬3∣m → ¬3∣x → m∣x →
    ApGood f (3^k*m) x → ¬3∣y → m∣y → ApGood f (3^k*m) y := by
  intro f x y k m hf ho hm hx hmx h hy hmy
  obtain ⟨j,hj⟩ := S hx hy k
  apply M (D hf ((show Odd (3:ℕ) by decide).pow.mul ho) h j)
  apply (Nat.modEq_and_modEq_iff_modEq_mul
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hm).pow_left _)).mp
  exact ⟨hj,(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hmx _)).trans
    (Nat.modEq_zero_iff_dvd.mpr hmy).symm⟩

theorem ap_seed (hf : Preserved f) (ho : Odd m) (hm : ¬3∣m) (hx : ¬3∣x)
    (hmx : m∣x) (h : ApGood f (3^k*m) x) (hy : ¬3∣y) (hmy : m∣y) :
    ApGood f (3^k*m) y :=
  ap_seed_of ap_spin ap_double ap_move hf ho hm hx hmx h hy hmy

end
end Coverage.Shade
