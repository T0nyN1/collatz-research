import Coverage.HingeFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio
def Door (x L c y z : ℕ) : Prop := ∀ {t}, Flank x y z t → L≤t+c

def Band (x L c a b d e : ℕ) : Prop :=
  ∀ n : ℕ, Door x L c (a+b*n) (d+e*n)

abbrev HitLine (j a b y z : ℕ) := 2^j∣b ∧ F j a=y ∧ 3^odds j a*(b/2^j)=z

theorem hinge_gate_of (F₀ : type_of% @hinge_fork) (B : type_of% @border_rebase)
    {x L c y z : ℕ} (hy : 9≤y)
    (a : Door x L c y z) (b : Door x L c (9*y+8) z) : Door x L c (3*y+2) z := by
  intro t h
  have hm : Flank x z (3*y+2) t := Or.symm h
  obtain ⟨i,hp,he|he⟩ := F₀ hy
  · exact a (Or.symm (B hm he hp))
  exact b (Or.symm (B hm he hp))

theorem hinge_gate {x L c y z : ℕ} (hy : 9≤y)
    (a : Door x L c y z) (b : Door x L c (9*y+8) z) : Door x L c (3*y+2) z :=
  hinge_gate_of hinge_fork border_rebase hy a b

end
end Coverage.Direct
