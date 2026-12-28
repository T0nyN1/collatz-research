import Coverage.SidCode
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem sid_cube_of (C : type_of% @sid_code) {p q k : ℕ} {y a : ℕ → ℤ}
    (b : ArcBand p q) (d : SidData p q k y a) (hk : k ≤ q)
    (hl : 0 < Sep.delta p q) (hs : 3 ≤ k) :
    (k:ℝ)^3*Sep.delta p q < 576*q := by
  have he : ∃ j : ℕ, k ≤ 2*3^j := ⟨k,by have := Nat.lt_pow_self (n:=k) (by decide : 1<3);omega⟩
  have hm := Nat.find_spec he
  obtain ⟨t,ht⟩ : ∃ t, Nat.find he=t+1 := by
    cases h : Nat.find he with
    | zero => rw [h] at hm;norm_num at hm;omega
    | succ t => exact ⟨t,rfl⟩
  have hb := Nat.find_min he (show t < Nat.find he by omega)
  have hlt : 3^(3*t+1)*Sep.delta p q < 8*(q:ℝ) :=
    lt_of_not_ge (fun h => hb (C b d hk hl h))
  rw [ht,pow_succ] at hm
  have hr : (k:ℝ) ≤ 2*(3^t*3:ℝ) := by exact_mod_cast hm
  have h3 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg k) hr 3) hl.le
  rw [pow_succ,Nat.mul_comm 3 t,pow_mul] at hlt
  linarith only [h3,hlt]

theorem sid_cube {p q k : ℕ} {y a : ℕ → ℤ}
    (b : ArcBand p q) (d : SidData p q k y a) (hk : k ≤ q)
    (hl : 0 < Sep.delta p q) (hs : 3 ≤ k) :
    (k:ℝ)^3*Sep.delta p q < 576*q :=
  sid_cube_of sid_code b d hk hl hs
end
end Coverage.Direct
