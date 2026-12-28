import Coverage.FourEarly
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem four_rate (R : ℕ) :
    2^(R+7+1+1)*4^(R+1)<3^(R+(R+7)) := by
  induction R with
  | zero => decide
  | succ R ih =>
    rw [show R+1+7+1+1=(R+7+1+1)+1 by omega,pow_succ 2 (R+7+1+1),
        pow_succ 4 (R+1),show R+1+(R+1+7)=R+(R+7)+2 by omega,pow_add 3 _ 2]
    linarith only [ih,Nat.zero_le (3^(R+(R+7)))]

theorem four_visitor_of (A : type_of% @four_early) (B : type_of% @shift_bridge)
    {x R u : ℕ} (hx : x=3^R*u) (hr : x%16=11) (hd : 3^(R+7)∣16*4^R*u+11) :
    ∃ a, 0<a ∧ a<x ∧ F (3*R+15) a=F 4 x := by
  have hh : 3^(R+7) ∣ 2^1*oddFan 1 (4^R*(2*u)+1)+1 := by
    rw [show 2^1*oddFan 1 (4^R*(2*u)+1)+1=16*4^R*u+11 by rw [oddFan,oddFan];ring]
    exact hd
  obtain ⟨a,ha,hl,he⟩ := B (r:=2) hx (A hr).2.2 hh (four_rate R)
  exact ⟨a,ha,hl,by rw [show 3*R+15=R+7+1+2*1+2*R+2+3 by omega];exact he⟩

theorem four_visitor {x R u : ℕ} (hx : x=3^R*u) (hr : x%16=11)
    (hd : 3^(R+7)∣16*4^R*u+11) :
    ∃ a, 0<a ∧ a<x ∧ F (3*R+15) a=F 4 x :=
  four_visitor_of four_early shift_bridge hx hr hd
end
end Coverage.Direct
