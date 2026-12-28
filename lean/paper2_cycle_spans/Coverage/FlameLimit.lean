import Coverage.FlameAdvance
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio
set_option exponentiation.threshold 1024

theorem flame_limit_of (A : type_of% @flame_advance) (S : type_of% @flare_two) (H : type_of% @meter_halt)
    {x v g L : ℕ} (p : Meter x v g L) :
    ¬ 2^357 ∣ v+1 := by
  rintro ⟨f,hf⟩
  have hp := Nat.pos_of_mul_pos_left (by rw [←hf];omega : 0<2^357*f)
  have he : (2:ℕ)^357=8^(118+1) := by
    rw [show (357:ℕ)=3*(118+1) by decide,pow_mul];rfl
  rw [he] at hf
  obtain ⟨w,_,a,b,c,d⟩ := A S hf hp
  exact H (w:=w) p (show 0<1 by decide) (Or.inl ⟨⟨356,a.symm,b⟩,⟨356,c.symm,d⟩⟩)

theorem flame_limit {x v g L : ℕ} (p : Meter x v g L) :
    ¬ 2^357 ∣ v+1 :=
  flame_limit_of flame_advance flare_two meter_halt p

end
end Coverage.Direct
