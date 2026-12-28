import Coverage.AltCompanion
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem alt_entry_of (N : type_of% @neg_five_run) (C : type_of% @alt_companion)
    {x z M u m k : ℕ} (h : AltData x z M u m k) :
    F (3*M+1+2*m) z=3^m*k+1 ∧ AltVia x (3^m*k+2) := by
  have hc := h.link
  have hu := h.pos
  have he : F (3*M) z=2*(4^m*k+1) := by
    have := N h.init
    rw [mul_assoc 2] at hc
    omega
  have hf : 4^M*u≤x := by
    have hb : 4≤2^M := Nat.pow_le_pow_right (by decide : 0<2) h.high
    have hi := Nat.mul_le_mul_right (4^M*u) hb
    have heq : 2^M*(4^M*u)=8^M*u := by rw [←mul_assoc,←mul_pow,show (2:ℕ)*4=8 by decide]
    have := h.fee
    omega
  have hp : 1<4^M*u := by
    have hb : 16≤4^M := Nat.pow_le_pow_right (by decide : 0<4) h.high
    have := Nat.mul_le_mul hb hu
    omega
  have ha : F (2*M) (4^M*u-1)=2*(4^m*k+3) := by
    have hw : 4^M*u-1+1=2^(2*M)*u := by rw [pow_mul,show (2:ℕ)^2=4 by decide];omega
    have ht := (Guard.climb hw).1
    rw [pow_mul,show (3:ℕ)^2=9 by decide] at ht
    rw [mul_assoc 2] at hc
    omega
  constructor
  · rw [addF (3*M+1),addF (3*M),he,spur_two,alternating]
  exact ⟨4^M*u-1,by omega,by omega,0,2*M+1+2*m,by
    rw [addF (2*M+1),addF (2*M),ha,spur_two,C h.low];rfl⟩

theorem alt_entry {x z M u m k : ℕ} (h : AltData x z M u m k) :
    F (3*M+1+2*m) z=3^m*k+1 ∧ AltVia x (3^m*k+2) :=
  alt_entry_of neg_five_run alt_companion h

end
end Coverage.Direct
