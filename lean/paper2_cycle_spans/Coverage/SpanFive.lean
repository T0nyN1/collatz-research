import Coverage.PeelBan
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_five_of (N : type_of% @neg_five_run)
    {x j w y : ℕ} (hy : 0<y) (he : y+5=9^j*w)
    (hx : 8^j*w<x+5) : AltVia x y := by
  have hw : 0<w := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he;omega)
  have hp : 5<8^j*w := by
    by_cases hj : j=0
    · subst j;simpa using (show 5<9^0*w by omega)
    have hh : 8≤8^j := Nat.le_self_pow hj _
    have hg : 8^j≤8^j*w := Nat.le_mul_of_pos_right _ hw
    omega
  let a := 8^j*w-5
  have h : a+5=8^j*w := by unfold a;omega
  have ht := N h
  exact ⟨a,by omega,by omega,0,3*j,by change y=_;omega⟩

theorem span_five {x j w y : ℕ} (hy : 0<y) (he : y+5=9^j*w)
    (hx : 8^j*w<x+5) : AltVia x y :=
  span_five_of neg_five_run hy he hx

end
end Coverage.Direct
