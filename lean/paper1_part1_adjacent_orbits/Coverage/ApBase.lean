import Coverage.ApTranslate
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

theorem ap_base_of (A : type_of% @ap_advance) (T : type_of% @ap_translate) :
    ∀ {f : ℕ → ℝ} {x r k m : ℕ}, Preserved f → Odd m → 3^(r+1) ≡ 1 [MOD m] →
    ApGood f (3^k*m) x → ∃ e y, 0<e ∧ ¬3∣y ∧ m∣y ∧ ApGood f (3^e*m) y := by
  intro f x r k m hf ho he h
  have hm : 0<m := by rw [Nat.odd_iff] at ho;omega
  have hx := Nat.mod_lt x hm
  let j := m-x%m
  have hj : 0<j := by unfold j;omega
  refine ⟨(r+1)*j+k,along r j x,by positivity,along_unit _ _ hj,?_,?_⟩
  · apply Nat.modEq_zero_iff_dvd.mp
    apply (T ho he j x).trans
    apply ((Nat.mod_modEq x m).symm.add_right j).trans
    rw [show x%m+j=m by unfold j;omega,Nat.modEq_zero_iff_dvd]
  · rw [pow_add,mul_assoc]
    exact A hf ((show Odd (3:ℕ) by decide).pow.mul ho) h r j

theorem ap_base (hf : Preserved f) (ho : Odd m) (he : 3^(r+1) ≡ 1 [MOD m])
    (h : ApGood f (3^k*m) x) :
    ∃ e y, 0<e ∧ ¬3∣y ∧ m∣y ∧ ApGood f (3^e*m) y :=
  ap_base_of ap_advance ap_translate hf ho he h

end
end Coverage.Shade
