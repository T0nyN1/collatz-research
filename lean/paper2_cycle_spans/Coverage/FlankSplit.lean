import Coverage.FlankFar
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_split_of (S : type_of% @meter_split)
    {x v g L : ℕ} (p : Meter x v g L) {n t : ℕ}
    (h : Flank x (3*n+2) n t) : L+2≤t := by
  obtain ⟨r,e,hr⟩ := turn_exists n
  have hh := S (j:=t) p hr
  rcases h with ⟨h,e⟩|⟨h,e⟩
  · have := hh.1 h e;omega
  have := hh.2 h e;omega

theorem flank_split {x v g L : ℕ} (p : Meter x v g L) {n t : ℕ}
    (h : Flank x (3*n+2) n t) : L+2≤t :=
  flank_split_of meter_split p h

end
end Coverage.Direct
