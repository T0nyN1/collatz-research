import Coverage.SpanTen
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_unit_of (N : type_of% @Coverage.Guard.climb)
    {m D u e y : ℕ} (s : SpanData m D u) (hy : 0<y)
    (hp : e≤3*D+1) (he : y+1=3^e*u) : AltVia (3*m) y := by
  have h₁ : 1<2^e*u := by
    by_cases hh : e=0
    · subst e;simpa using (show 1<3^0*u by omega)
    have h₀ : 2≤2^e := Nat.le_self_pow hh _
    have := Nat.le_mul_of_pos_right (2^e) s.pos
    omega
  have ht : 2^e*u≤2*(m+1) := by
    have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) hp)
    rw [pow_succ',pow_mul,show (2:ℕ)^3=8 by decide,mul_assoc,←s.rise] at hh
    exact hh
  let a := 2^e*u-1
  have ha : a+1=2^e*u := by unfold a;omega
  have hg := (N ha).1
  have := s.large
  exact ⟨a,by omega,by omega,0,e,by change y=_;omega⟩

theorem span_unit {m D u e y : ℕ} (s : SpanData m D u) (hy : 0<y)
    (hp : e≤3*D+1) (he : y+1=3^e*u) : AltVia (3*m) y :=
  span_unit_of Coverage.Guard.climb s hy hp he

end
end Coverage.Direct
