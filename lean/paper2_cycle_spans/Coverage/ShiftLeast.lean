import Coverage.ShiftFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem shift_least_of (S : type_of% @shift_fork)
    {x R u j l k : ℕ} (hb : LeastBad x) (hx : x=3^R*u)
    (hd : 3^k ∣ 2^l*oddFan j (4^R*(2*u)+1)+1) :
    3^(R+k) ≤ 2^(k+l+1)*4^(R+j) := by
  by_contra! hc
  obtain ⟨a,t,s,_,hl,_,_,he⟩ := S (by have := bad_large hb.1;omega) hx hd hc
  have hf : Bad (F s a) := by rw [he];exact hb.1.along _
  exact hl.not_ge (hb.2 a (Pay.bad_back (t:=s) hf))

theorem shift_least {x R u j l k : ℕ} (hb : LeastBad x) (hx : x=3^R*u)
    (hd : 3^k ∣ 2^l*oddFan j (4^R*(2*u)+1)+1) :
    3^(R+k) ≤ 2^(k+l+1)*4^(R+j) :=
  shift_least_of shift_fork hb hx hd
end
end Coverage.Direct
