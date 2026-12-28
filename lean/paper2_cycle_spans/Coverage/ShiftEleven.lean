import Coverage.ShiftLeast
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem shift_eleven_of (S : type_of% @shift_least)
    {x R u k : ℕ} (hb : LeastBad x) (hx : x=3^R*u)
    (hd : 3^k ∣ 16*4^R*u+11) : 3^(R+k)≤2^(k+4)*4^R := by
  have hv := S (j:=1) (l:=1) (k:=k) hb hx (by
    rw [show 2^1*oddFan 1 (4^R*(2*u)+1)+1=16*4^R*u+11 by
      rw [oddFan,oddFan]; ring]
    exact hd)
  rw [pow_succ 4] at hv
  rw [pow_add 2 k 4]
  rw [show k+1+1=k+2 by omega,pow_add 2] at hv
  linarith only [hv]

theorem shift_eleven {x R u k : ℕ} (hb : LeastBad x) (hx : x=3^R*u)
    (hd : 3^k ∣ 16*4^R*u+11) : 3^(R+k)≤2^(k+4)*4^R :=
  shift_eleven_of shift_least hb hx hd
end
end Coverage.Direct
