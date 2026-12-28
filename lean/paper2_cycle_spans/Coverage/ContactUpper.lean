import Coverage.BorderLeast
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem contact_upper_of (B : type_of% @flank_back)
    {x v g L : ℕ} (p : Meter x v g L) : Flank x (8*v+1) (8*v) (3+L) := by
  have hv : Flank x (9*v+2) v L := by
    rcases p.side with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact Or.inl ⟨h,p.hit⟩
    exact Or.inr ⟨h,p.hit⟩
  have ha : F 3 (8*v+1)=9*v+2 := by change T (T (T _))=_;unfold T;split_ifs <;> omega
  have hb : F 3 (8*v)=v := by change T (T (T _))=_;unfold T;split_ifs <;> omega
  exact B hv ha hb

theorem contact_upper {x v g L : ℕ} (p : Meter x v g L) : Flank x (8*v+1) (8*v) (3+L) :=
  contact_upper_of flank_back p

end
end Coverage.Direct
