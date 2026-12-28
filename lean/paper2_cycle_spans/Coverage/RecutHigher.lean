import Coverage.RecutStart
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem recut_higher_of (S : type_of% @Coverage.shift)
    {z : ℕ} (hz : (3*z)%256=43) :
    F 8 (3*z-1)=F 8 (z-1) ∧ 2<F 8 (3*z-1) := by
  let u := z/256
  have he : z=185+256*u := by unfold u;omega
  have a : F 8 (184+2^8*u)=F 8 184+3^odds 8 184*u := (S 8 184 u).2.2
  have b : F 8 (554+2^8*(3*u))=F 8 554+3^odds 8 554*(3*u) := (S 8 554 (3*u)).2.2
  rw [show F 8 184=20 by decide,show odds 8 184=3 by decide] at a
  rw [show F 8 554=20 by decide,show odds 8 554=2 by decide] at b
  rw [show 184+2^8*u=z-1 by omega] at a
  rw [show 554+2^8*(3*u)=3*z-1 by omega] at b
  omega

theorem recut_higher {z : ℕ} (hz : (3*z)%256=43) :
    F 8 (3*z-1)=F 8 (z-1) ∧ 2<F 8 (3*z-1) :=
  recut_higher_of Coverage.shift hz

end
end Coverage.Direct
