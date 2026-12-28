import Coverage.YardOffset
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio


theorem yard_prune_of (L : type_of% @seven_ladder) (P : type_of% @yard_price) (K : type_of% @yard_fork) (O : type_of% @yard_offset)
    {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j) :
    ¬ SevenRow (q-1) ∧
    (3^(q+1)*j%4=1 → ¬ SevenRow q) ∧
    (3^(q+1)*j%4=3 → ¬ SevenRow (q-2)) := by
  have hd := (P b h).2.2
  have := h.size
  refine ⟨?_,?_,?_⟩
  · exact fun l => yard_block b (K b h).2 (L h hd (s:=1) (by omega) l)
  · exact fun ho l => yard_block b ((O b h).1 ho) (L h hd (s:=0) (by omega) l)
  · exact fun ho l => yard_block b ((O b h).2 ho) (L h hd (s:=2) (by omega) l)

theorem yard_prune {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j) :
    ¬ SevenRow (q-1) ∧
    (3^(q+1)*j%4=1 → ¬ SevenRow q) ∧
    (3^(q+1)*j%4=3 → ¬ SevenRow (q-2)) :=
  yard_prune_of seven_ladder yard_price yard_fork yard_offset b h

end
end Coverage.Direct
