import Coverage.ShiftPrice
import Coverage.ShiftSource
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem shift_bridge_of (P : type_of% @shift_price) (S : type_of% @shift_source)
    {x R u j l k r : ℕ} (hx : x=3^R*u) (he : F (r+3) (2*x+1)=F (r+2) x)
    (hd : 3^k ∣ 2^l*oddFan j (4^R*(2*u)+1)+1)
    (hc : 2^(k+l+1)*4^(R+j)<3^(R+k)) :
    ∃ a, 0<a ∧ a<x ∧ F (k+l+2*j+2*R+r+3) a=F (r+2) x := by
  have hp := P (u:=u) hc
  rw [←hx] at hp
  obtain ⟨a,ha,hl,_,hf⟩ := S (by rw [mul_left_comm];omega) hd hp
  have hh : F (2*R) (4^R*(2*u)+1)=2*x+1 := by
    rw [alternating,hx,mul_left_comm]
  refine ⟨a,ha,hl,?_⟩
  rw [show k+l+2*j+2*R+r+3=k+l+(2*j+1)+(2*R+r+2) by omega,
    addF _ (2*R+r+2),hf]
  change F (2*R+r+2) (F 1 (4^R*(2*u)+1))=_
  rw [←addF,show 1+(2*R+r+2)=2*R+(r+3) by omega,addF (2*R),hh,he]

theorem shift_bridge {x R u j l k r : ℕ} (hx : x=3^R*u)
    (he : F (r+3) (2*x+1)=F (r+2) x)
    (hd : 3^k ∣ 2^l*oddFan j (4^R*(2*u)+1)+1)
    (hc : 2^(k+l+1)*4^(R+j)<3^(R+k)) :
    ∃ a, 0<a ∧ a<x ∧ F (k+l+2*j+2*R+r+3) a=F (r+2) x :=
  shift_bridge_of shift_price shift_source hx he hd hc
end
end Coverage.Direct
