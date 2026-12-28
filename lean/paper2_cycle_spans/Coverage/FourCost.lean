import Coverage.FourEarly
import Coverage.FourPrefix
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem four_cost_of (E : type_of% @four_early) (P : type_of% @four_prefix)
    {x R u a s : ℕ} (hx : x=3^R*u) (hr : x%16=11)
    (hl : a<x) (he : F s a=F 4 x) : R+4≤odds s a := by
  have hy := (E hr).1
  rw [←he] at hy
  by_cases ht : s<4
  · have hq : (s=0 ∨ s=1 ∨ s=2 ∨ s=3) := by omega
    rcases hq with rfl|rfl|rfl|rfl
    · change 16*a=27*x+23 at hy;omega
    · change 16*T a=27*x+23 at hy
      unfold T at hy;split at hy <;> omega
    · change 16*T (T a)=27*x+23 at hy
      unfold T at hy;split_ifs at hy <;> omega
    · change 16*T (T (T a))=27*x+23 at hy
      unfold T at hy;split_ifs at hy <;> omega
  obtain ⟨n,hs⟩ := Nat.exists_eq_add_of_le (show 4≤s by omega)
  rw [add_comm] at hs
  subst s
  by_contra! h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show odds (n+4) a≤R+3 by omega)
  have hu : 0<u := by by_contra! hu;rw [show u=0 by omega,mul_zero] at hx;omega
  have hd : 3^odds (n+4) a*(3^j*u)=27*x := by
    rw [←mul_assoc,←pow_add,←hj,hx,pow_add 3 R 3]
    ring
  rw [←hd] at hy
  obtain ⟨ha,hb,hc⟩ := P hy
  rcases ha.eq_or_lt with hm|hm
  · have hv := hc hm.symm
    rw [hv,show (3:ℕ)^3=27 by decide] at hd
    have hs : 3^j*u=x := by omega
    have hw : 1≤2^n := one_le_pow₀ (by decide)
    rw [←hm,hs] at hl
    exact hl.not_ge (by simpa using Nat.mul_le_mul_right x hw)
  have hw := Nat.mul_le_mul_left (3^odds (n+4) a)
    (show 1≤a-2^n*(3^j*u) by omega)
  rw [Nat.mul_one] at hw
  have hz := Nat.mul_le_mul_right (3^j*u) (hw.trans hb)
  rw [hd,mul_right_comm (2^n) 23] at hz
  omega

theorem four_cost {x R u a s : ℕ} (hx : x=3^R*u) (hr : x%16=11)
    (hl : a<x) (he : F s a=F 4 x) : R+4≤odds s a :=
  four_cost_of four_early four_prefix hx hr hl he
end
end Coverage.Direct
