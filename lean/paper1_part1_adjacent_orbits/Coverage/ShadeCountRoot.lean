import Coverage.ShadeMany
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

open scoped Classical
variable {P : ℕ → Prop}

def SparseJoins : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ k, (hits unjoined k:ℝ) ≤ C*((2:ℝ)^corePower)^k

theorem shade_count_root_of (H : type_of% @shade_many) :
    AllReachOne ↔ SparseJoins := by
  constructor
  · intro h
    have he (n : ℕ) : ¬unjoined n := by
      obtain ⟨i,hi⟩ := short_of_all h (show 0<3*n+1 by omega)
      obtain ⟨j,hj⟩ := short_of_all h (show 0<3*n+2 by omega)
      exact fun hn => hn ⟨i,j,hi.trans hj.symm⟩
    refine ⟨1,by norm_num,fun k => ?_⟩
    rw [hits_eq]
    simp only [runSum,flag,ite_eq_right (he _),sum_const_zero]
    positivity
  rintro ⟨C,_,hc⟩
  by_contra hn
  have hs : corePower<high := by unfold high;exact lt_add_of_pos_right _ margin_pos
  obtain ⟨k,_,ht,hj⟩ := H hn hs C 0
  exact ht.not_ge ((Nat.cast_le.mpr hj).trans (hc k))

theorem shade_count_root : AllReachOne ↔ SparseJoins := shade_count_root_of shade_many

theorem sparse_close (E : type_of% @shade_count_root) (H : SparseJoins) :
    ∀ n : ℕ, 0<n → ∃ k : ℕ, orbit collatz k n=1 := E.mpr H

end
end Coverage.Shade
