import Coverage.SpurSource
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


theorem spur_thin_of (R : type_of% @first_fork)
    {x b : ℕ} (hb : 1<b) (ho : b%2=1)
    (ha : SpurAt x (b-1) ∨ (b%4=3 ∧ SpurAt x (2*b-1))) :
    SpurHit x b ∨ ∃ r, FirstEven b r ∧ F r b%4=2 := by
  obtain ⟨r,hr⟩ := first_even b
  rcases (R hb ho hr).2 with ⟨_,he⟩|⟨he,_⟩
  · left
    refine ⟨r+2,?_⟩
    rw [←he]
    rcases ha with h|⟨h,h'⟩
    · have ht : F 1 (b-1)=b/2 := by
        change T (b-1)=b/2
        unfold T;split <;> omega
      rw [←ht]
      exact (h.run 1).run _
    have ht : F 3 (2*b-1)=F 1 (b/2) := by
      change T (T (T (2*b-1)))=T (b/2)
      unfold T;split_ifs <;> omega
    rw [Nat.add_comm r 1,addF 1 r,←ht]
    exact (h'.run 3).run _
  exact Or.inr ⟨r,hr,he⟩

theorem spur_thin {x b : ℕ} (hb : 1<b) (ho : b%2=1)
    (ha : SpurAt x (b-1) ∨ (b%4=3 ∧ SpurAt x (2*b-1))) :
    SpurHit x b ∨ ∃ r, FirstEven b r ∧ F r b%4=2 :=
  spur_thin_of first_fork hb ho ha

end
end Coverage.Direct
