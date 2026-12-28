import Coverage.RangeStartPoint
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem range_frequent_of (E : type_of% @range_exit)
    {x h : ℕ} (hx : LeastBad x) (hh : x≤3^h) (t : ℕ) :
    ∃ i≤2*(h+2^h)+1, 3*x<F (t+i) x := by
  have hm := bad_large hx.1
  have high (k : ℕ) (hk : F k x%2=1) :
      ∃ i≤2*(h+2^h), 3*x<F (k+i) x := by
    rcases E (by omega : 1<x) hh (posF hx.1.1 k) hk with
      ⟨a,_,hl,i,_,j,_,he⟩ | ⟨i,hi,_,he⟩
    · have hb : Bad (F j a) := by rw [←he,←addF];exact hx.1.along _
      exact False.elim (hl.not_ge (hx.2 a (Pay.bad_back (t:=j) hb)))
    rw [←addF] at he
    exact ⟨i,hi,lt_of_le_of_ne he (range_ne hx.1.1 (least_odd hx) _).symm⟩
  by_cases h0 : 3*x<F t x
  · exact ⟨0,by omega,h0⟩
  by_cases ho : F t x%2=1
  · obtain ⟨i,hi,he⟩ := high t ho
    exact ⟨i,by omega,he⟩
  have hn : F (t+1) x%2=1 := by
    have hl : x≤F (t+2) x := hx.2 _ (hx.1.along (t+2))
    rw [addF t 2] at hl
    change x≤T (T (F t x)) at hl
    rw [addF t 1]
    change T (F t x)%2=1
    generalize F t x=z at *
    unfold T at hl ⊢
    split_ifs at hl ⊢ <;> omega
  obtain ⟨i,hi,he⟩ := high (t+1) hn
  exact ⟨1+i,by omega,by rw [←add_assoc];exact he⟩

theorem range_frequent {x h : ℕ} (hx : LeastBad x) (hh : x≤3^h) (t : ℕ) :
    ∃ i≤2*(h+2^h)+1, 3*x<F (t+i) x :=
  range_frequent_of range_exit hx hh t
end
end Coverage.Direct
