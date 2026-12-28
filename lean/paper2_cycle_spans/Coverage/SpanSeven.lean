import Coverage.SpanSeed
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_seven_of (S : type_of% @span_small) (P : type_of% @span_seed)
    {m D u e y : ℕ} (s : SpanData m D u) (hy : 0<y)
    (hp : e≤2*D+1) (he : y+7=3^e*u) : AltVia (3*m) y := by
  cases e with
  | zero =>
    rw [pow_zero,one_mul] at he
    exact S s hy (by omega)
  | succ e =>
    rw [pow_succ',mul_assoc] at he
    let z := 2*(3^e*u)-5
    have hz : z+5=3^e*(2*u) := by unfold z;rw [mul_left_comm (3^e)];omega
    have hn : 0<z := by unfold z;omega
    apply (P s hn (Or.inr (Or.inl ⟨rfl,by omega⟩)) hz).back
    refine ⟨0,1,?_⟩
    change y=T z
    unfold z T;split_ifs <;> omega

theorem span_seven {m D u e y : ℕ} (s : SpanData m D u) (hy : 0<y)
    (hp : e≤2*D+1) (he : y+7=3^e*u) : AltVia (3*m) y :=
  span_seven_of span_small span_seed s hy hp he

end
end Coverage.Direct
