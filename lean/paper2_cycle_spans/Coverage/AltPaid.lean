import Coverage.AltRows
import Coverage.AltMiddle
import Coverage.AltFee
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem alt_paid_of (B : type_of% @alt_fee) (L : type_of% @alt_lift) (R : type_of% @alt_rows) (D : type_of% @alt_middle)
    {x z M u m k : ℕ} (h : AltData x z M u m k) (hc : AltFree x M m k) :
    AltVia x (3^(m-1)*k-1) := by
  have hp : 0<k := by have := h.odd;omega
  have hlow := h.low
  have basic (he : 2^(m-1)*k≤x) : AltVia x (3^(m-1)*k-1) := by
    have ht : 2≤2^(m-1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤m-1)
    have := Nat.mul_le_mul ht hp
    have ha := (Guard.climb (show 2^(m-1)*k-1+1=2^(m-1)*k by omega)).1
    exact ⟨2^(m-1)*k-1,by omega,by omega,0,m-1,by change 3^(m-1)*k-1=_;omega⟩
  by_cases hm : m<M
  · rcases hc with hc|hc|hc
    · exact basic hc
    · exact basic (B h hc)
    obtain ⟨h₂,h₃,h₄,h₅,h₅',h₆,h₇,h₈,h₉⟩ := R
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact AltVia.arrive (L h hm h₂)
    · exact AltVia.arrive (L h hm h₃)
    · exact AltVia.arrive (L h hm h₄)
    · exact D h.odd (L h hm h₅) (L h hm h₅')
    · exact AltVia.arrive (L h hm h₆)
    · exact AltVia.arrive (L h hm h₇)
    · exact AltVia.arrive (L h hm h₈)
    exact AltVia.arrive (L h hm h₉)
  exact basic (B h (by omega))

theorem alt_paid {x z M u m k : ℕ} (h : AltData x z M u m k) (hc : AltFree x M m k) :
    AltVia x (3^(m-1)*k-1) :=
  alt_paid_of alt_fee alt_lift alt_rows alt_middle h hc

end
end Coverage.Direct
