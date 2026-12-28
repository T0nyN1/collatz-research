import Coverage.RecutStart
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem recut_lower_of (S : type_of% @Coverage.shift)
    {d : ℕ} (hd : d%32=23) :
    F 5 d=F 5 (3*d) ∧ 2<F 5 d := by
  let u := d/32
  have a : F 5 (23+2^5*u)=F 5 23+3^odds 5 23*u := (S 5 23 u).2.2
  have b : F 5 (69+2^5*(3*u))=F 5 69+3^odds 5 69*(3*u) := (S 5 69 (3*u)).2.2
  rw [show F 5 23=20 by decide,show odds 5 23=3 by decide] at a
  rw [show F 5 69=20 by decide,show odds 5 69=2 by decide] at b
  rw [show 23+2^5*u=d by unfold u;omega] at a
  rw [show 69+2^5*(3*u)=3*d by unfold u;omega] at b
  omega

theorem recut_lower {d : ℕ} (hd : d%32=23) :
    F 5 d=F 5 (3*d) ∧ 2<F 5 d :=
  recut_lower_of Coverage.shift hd

end
end Coverage.Direct
