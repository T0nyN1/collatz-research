import Coverage.HingeGate
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem hinge_walk_of (S : type_of% @Coverage.shift)
    {j a b y z : ℕ} (h : HitLine j a b y z) (n : ℕ) :
    F j (a+b*n)=y+z*n := by
  have hu : 2^j*(b/2^j)=b := Nat.mul_div_cancel' h.1
  have hh : F j (a+2^j*(b/2^j*n))=F j a+3^odds j a*(b/2^j*n) := (S j a _).2.2
  rwa [←mul_assoc,hu,←mul_assoc,h.2.1,h.2.2] at hh

theorem hinge_walk {j a b y z : ℕ} (h : HitLine j a b y z) (n : ℕ) :
    F j (a+b*n)=y+z*n :=
  hinge_walk_of Coverage.shift h n

end
end Coverage.Direct
