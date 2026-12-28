import Coverage.FlankThree
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_ban_of (B : type_of% @flank_three)
    {x v g L : ℕ} (p : Meter x v g L) :
    v%8≠3 ∧ ∀ {b}, Flank x (3*b) b L → b%8≠3 := by
  constructor
  · intro hv
    have h : Flank x (9*v+2) v L := by
      rcases p.side with ⟨h,e⟩|⟨h,e⟩
      · exact Or.inl ⟨h,e ▸ p.hit⟩
      exact Or.inr ⟨h,e ▸ p.hit⟩
    have := B p hv (Or.inl h)
    omega
  intro b h hb
  have := B p hb (Or.inr h)
  omega

theorem flank_ban {x v g L : ℕ} (p : Meter x v g L) :
    v%8≠3 ∧ ∀ {b}, Flank x (3*b) b L → b%8≠3 :=
  flank_ban_of flank_three p

end
end Coverage.Direct
