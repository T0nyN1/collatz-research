import Coverage.SpanFive
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

structure SpanData (m D u : ℕ) : Prop where
  rise : m+1=8^D*u
  high : 1≤D
  pos : 0<u

theorem SpanData.large {m D u : ℕ} (s : SpanData m D u) : 7≤m := by
  have hi : 8≤8^D := Nat.le_self_pow (Nat.ne_of_gt s.high) _
  have hh := Nat.le_mul_of_pos_right (8^D) s.pos
  have := s.rise
  omega

theorem span_small {m D u y : ℕ} (s : SpanData m D u) (hy : 0<y)
    (hl : y≤3*u) : AltVia (3*m) y := by
  have hi : 8≤8^D := Nat.le_self_pow (Nat.ne_of_gt s.high) _
  have hh := Nat.mul_le_mul_right u hi
  have := s.rise
  exact ⟨y,hy,by omega,RollHit.refl _⟩

end
end Coverage.Direct
