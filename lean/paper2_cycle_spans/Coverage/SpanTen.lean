import Coverage.SpanSeven
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_ten_of (S : type_of% @span_small) (P : type_of% @span_seed)
    {m D u e y : ℕ} (s : SpanData m D u) (hy : 0<y)
    (hp : e≤2*D+1) (he : y+10=3^e*u) : AltVia (3*m) y := by
  by_cases hs : e<2
  · have := Nat.mul_le_mul_right u (show 3^e≤3 from Nat.pow_le_pow_right
      (by decide : 0<3) (by omega : e≤1))
    exact S s hy (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤e by omega)
  rw [pow_add,mul_assoc,show (3:ℕ)^2=9 by decide] at he
  let z := 4*(3^j*u)-5
  have hz : z+5=3^j*(4*u) := by unfold z;rw [mul_left_comm (3^j)];omega
  have hn : 0<z := by unfold z;omega
  apply (P s hn (Or.inr (Or.inr ⟨rfl,by omega⟩)) hz).back
  refine ⟨0,2,?_⟩
  change y=T (T z)
  unfold z T;split_ifs <;> omega

theorem span_ten {m D u e y : ℕ} (s : SpanData m D u) (hy : 0<y)
    (hp : e≤2*D+1) (he : y+10=3^e*u) : AltVia (3*m) y :=
  span_ten_of span_small span_seed s hy hp he

end
end Coverage.Direct
