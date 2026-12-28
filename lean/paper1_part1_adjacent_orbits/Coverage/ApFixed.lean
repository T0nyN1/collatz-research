import Coverage.ApTranslate
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

theorem along_affine (r k x : ℕ) :
    along r k x=3^((r+1)*k)*x+along r k 0 := by
  induction k with
  | zero => simp [along_zero]
  | succ k ih =>
    rw [along_succ,along_succ,ih]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [guide_double,Nat.mul_add 2 _ (guide _ _),guide_double,Nat.mul_succ (r+1),pow_add]
    ring

theorem along_fixed (r L i : ℕ) :
    along r i (along r L 0) ≡ along r L 0 [MOD 3^L] := by
  have he : along r i (along r L 0)=along r L (along r i 0) := by
    unfold along
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,add_comm]
  rw [he,along_affine r L (along r i 0)]
  have hle : L≤(r+1)*L := Nat.le_mul_of_pos_left _ (by omega)
  have hd : 3^L ∣ 3^((r+1)*L)*along r i 0 := dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ hle) _
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right (along r L 0)

theorem ap_fixed_of (T : type_of% @ap_translate) :
    ∀ {r m : ℕ}, Odd m → 3^(r+1) ≡ 1 [MOD m] → ∀ e : ℕ, ∃ z : ℕ, ¬3∣z ∧
      m∣z ∧ ∀ i : ℕ, along r i z ≡ z [MOD 3^e] := by
  intro r m ho he e
  have hm : 0<m := by rw [Nat.odd_iff] at ho;omega
  let L := m*(e+1)
  have hl : e+1≤L := Nat.le_mul_of_pos_left _ hm
  refine ⟨along r L 0,along_unit _ _ (by omega),?_,
    fun i => (along_fixed r L i).of_dvd (Nat.pow_dvd_pow 3 (by omega))⟩
  apply Nat.modEq_zero_iff_dvd.mp
  apply (T ho he L 0).trans
  rw [zero_add,Nat.modEq_zero_iff_dvd]
  exact dvd_mul_right _ _

theorem ap_fixed (ho : Odd m) (he : 3^(r+1) ≡ 1 [MOD m]) (e : ℕ) :
    ∃ z : ℕ, ¬3∣z ∧ m∣z ∧ ∀ i : ℕ, along r i z ≡ z [MOD 3^e] :=
  ap_fixed_of ap_translate ho he e

end
end Coverage.Shade
