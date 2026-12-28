import Coverage.RangeStop
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem range_zero {z : ℕ} (hz : 0<z) (ho : z%2=1) : arcTick z 0=0 := arc_unique hz rfl ho

theorem range_short {z : ℕ} (hz : 0<z) (i : ℕ) (h : arcLen z i≤2) :
    ShortOdd (arcOdd z i) (arcOdd z (i+1)) := by
  obtain ⟨_,_,hp,he⟩ := arc_time hz i
  rcases (show arcLen z i=1 ∨ arcLen z i=2 by omega) with hs|hs
  · left;rw [hs] at he;exact he.symm
  right;rw [hs] at he;exact he.symm

theorem range_return_of (B : type_of% @third_back)
    {z L i j : ℕ} (hz : 0<z) (ho : z%2=1) (hl : i<j) (hu : j≤L)
    (hs : ∀ k<L, arcLen z k≤2) (he : arcOdd z i=arcOdd z j) :
    ∃ q, 0<q ∧ q≤L ∧ arcOdd z q=z := by
  have walk (a b : ℕ) (ht : a+b≤L) (hf : arcOdd z a=arcOdd z (a+b)) :
      arcOdd z b=z := by
    induction a with
    | zero =>
      rw [Nat.zero_add,show arcOdd z 0=z by rw [arcOdd,range_zero hz ho];rfl] at hf
      exact hf.symm
    | succ a ih =>
      rw [show a+1+b=a+b+1 by omega] at hf
      have h := range_short hz a (hs _ (by omega))
      rw [hf] at h
      exact ih (by omega) (B h (range_short hz _ (hs _ (by omega))))
  exact ⟨j-i,by omega,by omega,walk i _ (by omega) (by rwa [Nat.add_sub_of_le hl.le])⟩

theorem range_return {z L i j : ℕ} (hz : 0<z) (ho : z%2=1) (hl : i<j) (hu : j≤L)
    (hs : ∀ k<L, arcLen z k≤2) (he : arcOdd z i=arcOdd z j) :
    ∃ q, 0<q ∧ q≤L ∧ arcOdd z q=z :=
  range_return_of third_back hz ho hl hu hs he
end
end Coverage.Direct
