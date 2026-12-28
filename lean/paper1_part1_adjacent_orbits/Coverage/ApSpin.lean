import Coverage.ApOrder
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_spin_of (O : type_of% @ap_order) :
    ∀ {x y : ℕ}, ¬3∣x → ¬3∣y → ∀ k : ℕ, ∃ j : ℕ, 2^j*x ≡ y [MOD 3^k] := by
  intro x y hx hy k
  cases k with
  | zero => exact ⟨0,by rw [pow_zero,pow_zero,one_mul];unfold Nat.ModEq;omega⟩
  | succ k =>
    let D := 3^(k+1)
    have : NeZero D := ⟨by unfold D;positivity⟩
    let u : (ZMod D)ˣ := ZMod.unitOfCoprime 2 ((show Nat.Coprime 2 3 by decide).pow_right _)
    let a : (ZMod D)ˣ := ZMod.unitOfCoprime x
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hx).symm.pow_right _)
    let b : (ZMod D)ˣ := ZMod.unitOfCoprime y
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hy).symm.pow_right _)
    have hu : Subgroup.zpowers u=⊤ := by
      rw [←Subgroup.card_eq_iff_eq_top,Nat.card_zpowers,Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient,←orderOf_units]
      unfold u D
      rw [ZMod.coe_unitOfCoprime,Nat.cast_ofNat,O,Nat.totient_prime_pow_succ Nat.prime_three]
    have hm : b/a ∈ Submonoid.powers u :=
      mem_powers_iff_mem_zpowers.mpr (by rw [hu];exact Subgroup.mem_top _)
    obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp hm
    have ht : u^j*a=b := by rw [hj,div_mul_cancel]
    have hval := congrArg (fun z : (ZMod D)ˣ => (z : ZMod D)) ht
    refine ⟨j,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    simpa only [u,a,b,Units.val_mul,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,
      Nat.cast_mul,Nat.cast_pow] using hval

theorem ap_spin (hx : ¬3∣x) (hy : ¬3∣y) (k : ℕ) :
    ∃ j : ℕ, 2^j*x ≡ y [MOD 3^k] :=
  ap_spin_of ap_order hx hy k

end
end Coverage.Shade
