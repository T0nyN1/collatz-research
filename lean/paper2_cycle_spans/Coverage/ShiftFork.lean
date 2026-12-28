import Coverage.ShiftBridge
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem shift_fork_of (B : type_of% @first_fork) (C : type_of% @shift_bridge)
    {x R u j l k : ℕ} (hp : 1<x) (hx : x=3^R*u)
    (hd : 3^k ∣ 2^l*oddFan j (4^R*(2*u)+1)+1)
    (hc : 2^(k+l+1)*4^(R+j)<3^(R+k)) :
    ∃ a t s, 0<a ∧ a<x ∧ 2^t≤4*(x+1) ∧ s≤k+l+2*j+2*R+t+1 ∧ F s a=F t x := by
  rcases Nat.mod_two_eq_zero_or_one x with he|ho
  · exact ⟨x/2,1,0,by omega,by omega,by norm_num;omega,by omega,
      by change x/2=T x;rw [T,ite_eq_left he]⟩
  obtain ⟨r,hr⟩ := first_even x
  obtain ⟨hv,hh⟩ := B hp ho hr
  have ht : 2^(r+2)≤4*(x+1) := by rw [pow_add];omega
  rcases hh with ⟨_,ha⟩|⟨_,ha⟩
  · exact ⟨x/2,r+2,r+1,by omega,by omega,ht,by omega,ha⟩
  obtain ⟨a,ha,hl,he⟩ := C hx ha hd hc
  exact ⟨a,r+2,k+l+2*j+2*R+r+3,ha,hl,ht,by omega,he⟩

theorem shift_fork {x R u j l k : ℕ} (hp : 1<x) (hx : x=3^R*u)
    (hd : 3^k ∣ 2^l*oddFan j (4^R*(2*u)+1)+1)
    (hc : 2^(k+l+1)*4^(R+j)<3^(R+k)) :
    ∃ a t s, 0<a ∧ a<x ∧ 2^t≤4*(x+1) ∧ s≤k+l+2*j+2*R+t+1 ∧ F s a=F t x :=
  shift_fork_of first_fork shift_bridge hp hx hd hc
end
end Coverage.Direct
