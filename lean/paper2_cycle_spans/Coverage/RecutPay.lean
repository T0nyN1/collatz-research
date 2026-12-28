import Coverage.RecutStart
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem recut_pay {g z u i h : ℕ} (ht : F u g=1)
    (he : F i g=F h z) (hp : 2<F i g) : i≤u ∧ F (h+(u-i)) z=1 := by
  have hi : i≤u := by
    by_contra! hh
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh.le
    rw [hk,addF,ht] at hp
    have ha : F k 1=1 ∨ F k 1=2 := Coverage.one_small k
    omega
  exact ⟨hi,by rw [addF,←he,←addF,Nat.add_sub_of_le hi,ht]⟩

end
end Coverage.Direct
