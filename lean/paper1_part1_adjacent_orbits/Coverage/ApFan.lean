import Coverage.ApSeed
import Coverage.ApFixed
import Coverage.ApRaise
import Coverage.ApUnits
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

theorem ap_fan_of (F : type_of% @ap_fixed) (S : type_of% @ap_seed)
    (O : type_of% @ap_spin) (T : type_of% @ap_translate) (A : type_of% @ap_advance)
    (R : type_of% @ap_raise) (M : type_of% @ap_move) (H : type_of% @ap_half) :
    ∀ {f : ℕ → ℝ} {x r k m : ℕ}, Preserved f → Odd m → ¬3∣m →
    3^(r+1) ≡ 1 [MOD m] → ¬3∣x → m∣x → ApGood f (3^k*m) x →
      AllUnits f (3^((r+1)*m+k)*m) := by
  intro f x r k m hf ho hm he hx hmx h y hy
  let e := (r+1)*m+k
  have hp : 0<m := by rw [Nat.odd_iff] at ho;omega
  obtain ⟨z,hz,hzm,hfix⟩ := F ho he e
  obtain ⟨j,hj⟩ := O hy hz e
  let i := (2^j*y)%m
  have hi : i≤m := (Nat.mod_lt _ hp).le
  have hg := A hf ((show Odd (3:ℕ) by decide).pow.mul ho)
    (S hf ho hm hx hmx h hz hzm) r i
  rw [←mul_assoc,←pow_add] at hg
  have hr : ApGood f (3^e*m) (along r i z) :=
    R hg (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) k)
  have h1 : along r i z ≡ 2^j*y [MOD m] := by
    apply (T ho he i z).trans
    apply ((Nat.modEq_zero_iff_dvd.mpr hzm).add_right i).trans
    rw [zero_add]
    exact Nat.mod_modEq _ _
  have h2 : along r i z ≡ 2^j*y [MOD 3^e*m] :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hm).pow_left _)).mp
      ⟨(hfix i).trans hj.symm,h1⟩
  have h3 := M hr h2
  have hh (l : ℕ) (hl : ApGood f (3^e*m) (2^l*y)) : ApGood f (3^e*m) y := by
    induction l with
    | zero => simpa using hl
    | succ l ih =>
      rw [pow_succ',mul_assoc] at hl
      exact ih (H hf hl (Nat.ModEq.refl _))
  exact hh j h3

theorem ap_fan (hf : Preserved f) (ho : Odd m) (hm : ¬3∣m)
    (he : 3^(r+1) ≡ 1 [MOD m]) (hx : ¬3∣x) (hmx : m∣x) (h : ApGood f (3^k*m) x) :
    AllUnits f (3^((r+1)*m+k)*m) :=
  ap_fan_of ap_fixed ap_seed ap_spin ap_translate ap_advance ap_raise ap_move ap_half
    hf ho hm he hx hmx h

end
end Coverage.Shade
