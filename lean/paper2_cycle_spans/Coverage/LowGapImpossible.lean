import Coverage.LowClock
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem low_gap_impossible {p q d : ℕ} (hp : 3≤p) :
    2^p*d ≠ 3^q*d+3^(q-1) := by
  intro he
  have hpos : 0<3^(q-1) := by positivity
  have hl : 3^q<2^p := by
    by_contra! hn
    have hm := Nat.mul_le_mul_right d hn
    omega
  let D := 2^p-3^q
  have hd : D*d=3^(q-1) := by unfold D;rw [Nat.sub_mul];omega
  have hb : D ∣ 3^q :=
    dvd_trans (show D ∣ 3^(q-1) from ⟨d,hd.symm⟩) (Nat.pow_dvd_pow _ (by omega))
  have ha : D ∣ 2^p := by
    have hv : D+3^q=2^p := by unfold D;omega
    exact hv ▸ (show D ∣ D+3^q from dvd_add (dvd_refl _) hb)
  have hc : Nat.Coprime (2^p) (3^q) := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have hu := Nat.dvd_one.mp (hc.gcd_eq_one ▸ (Nat.dvd_gcd ha hb) : D ∣ 1)
  have h₀ : 8 ∣ 2^p := Nat.pow_dvd_pow 2 hp
  have h₁ := Nat.mod_eq_zero_of_dvd h₀
  have h₂ : 3^q%8=1 ∨ 3^q%8=3 := by
    clear he hpos hl hd hb ha hc hu D
    induction q with
    | zero => left;decide
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  unfold D at hu
  omega

end
end Coverage.Direct
