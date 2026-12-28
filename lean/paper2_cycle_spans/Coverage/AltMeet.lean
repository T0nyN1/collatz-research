import Coverage.AltGate
import Coverage.AltEntry
import Coverage.AltPaid
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem alt_meet_of (E : type_of% @alt_entry) (P : type_of% @alt_paid) (G : type_of% @alt_gate)
    {x z M u m k : ℕ} (h : AltData x z M u m k) (hc : AltFree x M m k) : AltVia x z := by
  obtain ⟨he,hb⟩ := E h
  have hp : 0<k := by have := h.odd;omega
  have hlow := h.low
  have ht : 3≤3^(m-1) := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤m-1)
  have hA := Nat.mul_le_mul ht hp
  have ho (i : ℕ) : 3^i*k%2=1 := by
    induction i with
    | zero => simpa using h.odd
    | succ i ih => rw [pow_succ',mul_assoc];omega
  have hr : 3^m*k=3*(3^(m-1)*k) := by rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤m)]
  rw [hr] at hb he
  exact (G (by omega) (ho _) (P h hc) hb).back ⟨_,0,he⟩

theorem alt_meet {x z M u m k : ℕ} (h : AltData x z M u m k) (hc : AltFree x M m k) : AltVia x z :=
  alt_meet_of alt_entry alt_paid alt_gate h hc

end
end Coverage.Direct
