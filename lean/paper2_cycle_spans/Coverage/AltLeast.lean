import Coverage.AltMeet
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem alt_least_of (D : type_of% @alt_meet)
    {x z M u m k : ℕ} (h : AltData x z M u m k) (hx : LeastBad x) (hz : Bad z) :
    x<2^(m-1)*k ∧ 100*m<17*M ∧ 7<m ∧ m≠18 ∧ m≠36 := by
  have he : ¬ AltFree x M m k := by
    intro hc
    obtain ⟨a,_,hl,ha⟩ := D h hc
    exact hl.not_ge (hx.2 _ (ha.bad hz))
  have := h.low
  unfold AltFree AltSmall at he
  omega

theorem alt_least {x z M u m k : ℕ} (h : AltData x z M u m k) (hx : LeastBad x) (hz : Bad z) :
    x<2^(m-1)*k ∧ 100*m<17*M ∧ 7<m ∧ m≠18 ∧ m≠36 :=
  alt_least_of alt_meet h hx hz

end
end Coverage.Direct
