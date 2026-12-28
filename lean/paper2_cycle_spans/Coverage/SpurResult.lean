import Coverage.SpurStrip
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


theorem spur_result_of (N : type_of% @neg_five_run) (G : type_of% @gate_full) (B : type_of% @spur_budget) (S : type_of% @spur_strip)
    {x z m u : ℕ} (hx : 3*z<4*x+5) (h : z+5=8^(m+1)*u)
    (hu : u%2=1) : SpurHit x z ∨ SpurShape (F (3*(m+1)) z) := by
  have hp : 0<u := by omega
  have hj (j : ℕ) : 9^j*u%8=u%8 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',mul_assoc];omega
  have he := N h
  have hc := hj (m+1)
  have h₀ : F (3*(m+1)) z%2=0 := by omega
  by_cases hn : F (3*(m+1)) z%8=0
  · obtain ⟨a,i,j,ha,hl,_,hd,_⟩ := G (show 3*z<8*x+25 by omega) h (by omega)
    exact Or.inl ⟨i,a,ha,hl,j,hd.symm⟩
  by_cases ht : m=0 ∧ u=1
  · obtain ⟨rfl,rfl⟩ := ht
    have hz : z=3 := by omega
    exact Or.inl (SpurHit.back (t:=5) (y:=1) (by rw [hz];decide) (spur_low (by decide) (by omega)))
  by_cases hm : m<2
  · have hdrop : 0<F (3*(m+1)) z/2 ∧ F (3*(m+1)) z/2<x := by
      interval_cases m <;> omega
    have hd : F 1 (F (3*(m+1)) z)=F (3*(m+1)) z/2 := by
      change T _ = _
      unfold T
      simp [h₀]
    exact Or.inl (SpurHit.back (t:=3*(m+1)) rfl (SpurHit.back hd (spur_low hdrop.1 hdrop.2)))
  obtain ⟨k,hk⟩ : ∃ k,m=k+2 := ⟨m-2,by omega⟩
  subst m
  obtain ⟨w,hw,hb,H⟩ := B (m:=k) hx h hp
  rcases S H (by rw [hw,pow_succ',mul_assoc];omega) (by rwa [←hb]) (by rwa [←hb]) with h'|h'
  · exact Or.inl (h'.back hb)
  exact Or.inr (hb.symm ▸ h' : SpurShape (F (3*(k+3)) z))

theorem spur_result {x z m u : ℕ} (hx : 3*z<4*x+5) (h : z+5=8^(m+1)*u)
    (hu : u%2=1) : SpurHit x z ∨ SpurShape (F (3*(m+1)) z) :=
  spur_result_of neg_five_run gate_full spur_budget spur_strip hx h hu

end
end Coverage.Direct
