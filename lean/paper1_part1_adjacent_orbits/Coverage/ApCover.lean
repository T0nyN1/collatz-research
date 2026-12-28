import Coverage.ApFan
import Coverage.ApBase
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

theorem ap_cover_of (B : type_of% @ap_base) (F : type_of% @ap_fan) :
    ∀ {f : ℕ → ℝ} {d x : ℕ}, Preserved f → Odd d → ApGood f d x →
      ∃ p, Odd p ∧ AllUnits f (3*p) := by
  intro f d x hf hd h
  have hp : d≠0 := by rw [Nat.odd_iff] at hd;omega
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hp 3 (by decide)
  have ho : Odd m := Nat.coprime_two_right.mp
    ((Nat.coprime_two_right.mpr hd).of_dvd_left (dvd_mul_left _ _))
  have hpos : 0<m := by rw [Nat.odd_iff] at ho;omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hpos).ne'
  have he := Nat.ModEq.pow_totient (Nat.prime_three.coprime_iff_not_dvd.mpr hm)
  rw [hr] at he
  obtain ⟨e,y,he',hy,hmy,hg⟩ := B hf ho he h
  have hu := F hf ho hm he hy hmy hg
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (show (r+1)*m+e≠0 by omega)
  rw [ha,pow_succ',mul_assoc] at hu
  exact ⟨_,(show Odd (3:ℕ) by decide).pow.mul ho,hu⟩

theorem ap_cover (hf : Preserved f) (hd : Odd d) (h : ApGood f d x) :
    ∃ p, Odd p ∧ AllUnits f (3*p) :=
  ap_cover_of ap_base ap_fan hf hd h

end
end Coverage.Shade
