import Coverage.ClockPush
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem clock_peel_of (P : type_of% @clock_push) :
    ∀ {d : ℕ}, 0<d → ∀ x : ℕ, ∃ a b, Odd a ∧ a≤d^2 ∧
      ∀ p k n, late a b p k n → late d x p k n := by
  have aux (e u y : ℕ) (hu : Odd u) : ∃ a b, Odd a ∧ a≤3^e*u ∧
      ∀ p k n, late a b p k n → late (2^e*u) y p k n := by
    induction e generalizing u y with
    | zero => exact ⟨u,y,hu,by simp,by simp⟩
    | succ e ih =>
      rw [pow_succ' 2,mul_assoc]
      obtain ⟨r,s,hr,hp⟩ := P (2^e*u) y
      rcases hr with h|h
      · subst r
        obtain ⟨a,b,ha,hb,hg⟩ := ih u s hu
        exact ⟨a,b,ha,hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
          (by decide) (Nat.le_succ _))),fun p k n h' => hp p k n (hg p k n h')⟩
      subst r
      rw [show 3*(2^e*u)=2^e*(3*u) by ring] at hp
      obtain ⟨a,b,ha,hb,hg⟩ := ih (3*u) s ((show Odd (3:ℕ) by decide).mul hu)
      rw [pow_succ 3,mul_assoc]
      exact ⟨a,b,ha,hb,fun p k n h' => hp p k n (hg p k n h')⟩
  intro d hd x
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  obtain ⟨a,b,ha,hb,hg⟩ := aux e u x hu
  refine ⟨a,b,ha,hb.trans ?_,hg⟩
  rw [mul_pow,←pow_mul,mul_comm e,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.le_self_pow (by decide) u)

theorem clock_peel (hd : 0<d) (x : ℕ) : ∃ a b, Odd a ∧ a≤d^2 ∧
    ∀ p k n, late a b p k n → late d x p k n :=
  clock_peel_of clock_push hd x

end
end Coverage.Shade
