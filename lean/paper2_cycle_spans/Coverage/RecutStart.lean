import Coverage.BorderLeast
import Coverage.FlankHighCore
import Coverage.FlankBack
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio
open Coverage.CoprimeAttack.FlankHigh

def RecutMin (x J : ℕ) : Prop := ∀ {a k}, 0<a → Flank x (a+1) a k → J≤k

structure Recut (x J s d : ℕ) : Prop where
  least : RecutMin x J
  size : 2≤s
  core : d%6=3
  edge : Flank x (2^s*d-1) (2^s*d) J
  even : (3^s*d-1)%4=2

theorem recut_start_of (C : type_of% @Guard.climb) (H : type_of% @high_half)
    {k z : ℕ} (hz : 2≤z) :
    F k (2^k*z-1)=3^k*z-1 ∧ F k (2^k*z)=z := by
  have hp : 0<2^k*z := by positivity
  have ht := (C (show 2^k*z-1+1=2^k*z by omega)).1
  exact ⟨by omega,H k z⟩

theorem recut_start {k z : ℕ} (hz : 2≤z) :
    F k (2^k*z-1)=3^k*z-1 ∧ F k (2^k*z)=z :=
  recut_start_of Guard.climb high_half hz

end
end Coverage.Direct
