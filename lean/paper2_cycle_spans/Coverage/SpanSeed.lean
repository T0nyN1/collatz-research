import Coverage.SpanSmall
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_seed_of (P : type_of% @span_five)
    {m D u b e y : ℕ} (s : SpanData m D u)
    (hy : 0<y) (hb : (b=1 ∧ e≤2*D+1) ∨ (b=2 ∧ e≤2*D) ∨ (b=4 ∧ e<2*D))
    (he : y+5=3^e*(b*u)) : AltVia (3*m) y := by
  let j := e/2
  let w := 3^(e%2)*(b*u)
  have hl : j≤D := by unfold j;omega
  have hh : y+5=9^j*w := by
    unfold w
    rw [he,←mul_assoc (9^j) (3^(e%2)) (b*u),show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,
      show 2*j+e%2=e by unfold j;omega]
  apply P hy hh
  have hc : 8^j*w≤3*(m+1) := by
    rw [s.rise]
    unfold w
    by_cases hf : j=D
    · have hg : 3^(e%2)*b≤3 := by
        rcases Nat.mod_two_eq_zero_or_one e with h|h <;> rw [h] <;> norm_num <;>
          unfold j at hf <;> omega
      rw [hf,←mul_assoc (3^(e%2)) b u,mul_left_comm]
      exact Nat.mul_le_mul_right _ hg
    have hj : 8*(8^j*u)≤8^D*u := by
      rw [←mul_assoc,←pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hg : 3^(e%2)*b≤12 := by
      rcases Nat.mod_two_eq_zero_or_one e with h|h <;> rw [h] <;> norm_num <;> omega
    rw [←mul_assoc (3^(e%2)) b u,mul_left_comm]
    have := Nat.mul_le_mul_right (8^j*u) hg
    omega
  omega

theorem span_seed {m D u b e y : ℕ} (s : SpanData m D u)
    (hy : 0<y) (hb : (b=1 ∧ e≤2*D+1) ∨ (b=2 ∧ e≤2*D) ∨ (b=4 ∧ e<2*D))
    (he : y+5=3^e*(b*u)) : AltVia (3*m) y :=
  span_seed_of span_five s hy hb he

end
end Coverage.Direct
