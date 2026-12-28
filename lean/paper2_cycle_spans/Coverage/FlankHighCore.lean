import Coverage.FlankPass
import Coverage.Shift

namespace Coverage.CoprimeAttack.FlankHigh
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Coverage.GcdAttack.Trio
noncomputable section


/-- Read an initial string of zero bits, including the empty string. -/
theorem high_half (j z : ℕ) : F j (2^j*z)=z := by
  induction j with
  | zero => change 2^0*z=z; simp
  | succ j ih =>
    have he : F 1 (2^(j+1)*z)=2^j*z := by
      change T _=_
      rw [pow_succ',mul_assoc]
      unfold T
      split <;> omega
    nth_rw 1 [add_comm j 1]
    rw [addF,he,ih]

theorem high_core_of (A : type_of% @flank_adjacent) (B : type_of% @Guard.climb)
    (C : type_of% @high_half)
    {x v g L y z j k : ℕ} (p : Meter x v g L) (hy : RollHit x y)
    (hm : z%3≠0) (hj : y+1=3^j*z) (hk : F k z=1) : L≤j+k := by
  have hz : 0<z := by omega
  have hpos : 1<2^j*z := by
    cases j with
    | zero =>
      simp only [pow_zero,one_mul] at hj ⊢
      have := (hy.bad p.least.1).1
      omega
    | succ j =>
      have h : 0<2^j*z := by positivity
      rw [pow_succ',mul_assoc]
      omega
  have hd : (2^j*z)%3≠0 := by
    intro h
    have h3 : Nat.Prime 3 := by decide
    rcases h3.dvd_mul.mp (Nat.dvd_iff_mod_eq_zero.mpr h) with h|h
    · exact (by decide : ¬3 ∣ 2) (h3.dvd_of_dvd_pow h)
    exact hm (Nat.dvd_iff_mod_eq_zero.mp h)
  set a := 2^j*z-1
  have ha : a+1=2^j*z := by unfold a;omega
  have he := (B ha).1
  have hu : RollHit x a := by
    refine hy.trans ⟨0,j,?_⟩
    change y=F j a
    omega
  have hl : F (j+k) (a+1)=1 := by rw [addF,ha,C,hk]
  exact (A p (by omega : 0<a) (by omega) (Or.inr ⟨hu,hl⟩)).1

theorem high_core {x v g L y z j k : ℕ} (p : Meter x v g L) (hy : RollHit x y)
    (hm : z%3≠0) (hj : y+1=3^j*z) (hk : F k z=1) : L≤j+k :=
  high_core_of flank_adjacent Guard.climb high_half p hy hm hj hk

end
end Coverage.CoprimeAttack.FlankHigh

