import Coverage.SidBack
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem sid_coprime {p q : ℕ} (b : ArcBand p q) : q.Coprime p := by
  have := b.size
  obtain ⟨m,_,hm⟩ := b.reach 0 (by omega) 1 (by omega)
  have hq := Nat.gcd_dvd_left q p
  have hp := Nat.gcd_dvd_right q p
  have hd (n : ℕ) : q.gcd p ∣ (arcJump p q)^[n] 0 := by
    induction n with
    | zero => exact dvd_zero _
    | succ n ih =>
      rw [Function.iterate_succ_apply',arcJump]
      split
      · exact Nat.dvd_sub (dvd_add hq ih) hp
      exact Nat.dvd_sub (dvd_add (dvd_mul_of_dvd_right hq _) ih) hp
  have h := hd m
  rw [hm] at h
  exact Nat.dvd_one.mp h
end
end Coverage.Direct
