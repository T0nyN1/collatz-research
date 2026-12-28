import Coverage.ForkDrop
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem least_fork_of (D : type_of% @fork_drop) :
    ∀ {x R j u : ℕ}, LeastBad x → x = 3^R*u →
    3^j ∣ 4^R*u+1 → 3^(R+j) ≤ 2^(j+1)*4^R := by
  intro x R j u hx h hd
  by_contra! hc
  obtain ⟨a,t,s,_,hl,_,_,he⟩ := D (by have := bad_large hx.1; omega : 1 < x) h hd hc
  have hb : Bad (F s a) := by rw [he];exact hx.1.along t
  exact hl.not_ge (hx.2 _ (Pay.bad_back (t:=s) hb))

theorem least_fork {x R j u : ℕ} (hx : LeastBad x) (h : x = 3^R*u)
    (hd : 3^j ∣ 4^R*u+1) : 3^(R+j) ≤ 2^(j+1)*4^R :=
  least_fork_of fork_drop hx h hd
end
end Coverage.Direct
