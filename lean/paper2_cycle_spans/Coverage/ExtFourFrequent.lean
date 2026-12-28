import Coverage.ExtFourStart
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem ext_four_frequent_of (E : type_of% @ext_four_exit)
    {x N : ℕ} (hx : LeastBad x) (hn : 140^20*x^9≤N^20) (t : ℕ) :
    ∃ i≤2*N+2, ExtFourHigh x (F (t+i) x) ∧
      ((F t x%2=1 ∨ F t x≤4*x) → F (t+i) x%2=1) := by
  have hm := bad_large hx.1
  have high (k : ℕ) (hk : F k x%2=1) :
      ∃ i≤2*N, ExtFourHigh x (F (k+i) x) ∧ F (k+i) x%2=1 := by
    rcases E (by omega : 1<x) hn (posF hx.1.1 k) hk with
      ⟨a,_,hl,i,_,j,_,he⟩ | ⟨i,hi,hd,he⟩
    · have hb : Bad (F j a) := by rw [←he,←addF];exact hx.1.along _
      exact False.elim (hl.not_ge (hx.2 a (Pay.bad_back (t:=j) hb)))
    rw [←addF] at hd he
    exact ⟨i,hi,he,hd⟩
  by_cases h : F t x%2=1 ∨ F t x≤4*x
  · obtain ⟨m,hk,ho⟩ : ∃ m≤2,F (t+m) x%2=1 := by
      by_cases h0 : F t x%2=1
      · exact ⟨0,by decide,h0⟩
      by_cases h1 : F (t+1) x%2=1
      · exact ⟨1,by decide,h1⟩
      have hu := h.resolve_left h0
      have hl : x≤F (t+2) x := hx.2 _ (hx.1.along (t+2))
      have he : F (t+2) x=x := by
        rw [addF t 1] at h1
        rw [addF t 2] at hl ⊢
        change T (F t x)%2≠1 at h1
        change x≤T (T (F t x)) at hl
        change T (T (F t x))=x
        generalize F t x=z at *
        unfold T at hl h1 ⊢
        split_ifs at hl h1 ⊢ <;> omega
      exact ⟨2,le_rfl,by rw [he];exact least_odd hx⟩
    obtain ⟨i,hi,he,hh⟩ := high (t+m) ho
    exact ⟨m+i,by omega,by rw [←add_assoc];exact he,fun _ => by rw [←add_assoc];exact hh⟩
  have h4 : 4*x<F t x := lt_of_not_ge (fun hn' => h (Or.inr hn'))
  exact ⟨0,by omega,⟨by rw [Nat.add_zero];omega,fun _ => h4⟩,fun h' => False.elim (h h')⟩

theorem ext_four_frequent {x N : ℕ} (hx : LeastBad x) (hn : 140^20*x^9≤N^20) (t : ℕ) :
    ∃ i≤2*N+2, ExtFourHigh x (F (t+i) x) ∧
      ((F t x%2=1 ∨ F t x≤4*x) → F (t+i) x%2=1) :=
  ext_four_frequent_of ext_four_exit hx hn t
end
end Coverage.Direct
