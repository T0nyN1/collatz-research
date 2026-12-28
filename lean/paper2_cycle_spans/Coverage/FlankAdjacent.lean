import Coverage.FlankLoan
import Coverage.FlankPower
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_adjacent_of (D : type_of% @flank_far) (M : type_of% @flank_move) (S : type_of% @flank_split) (O : type_of% @flank_odd) (B : type_of% @flank_loan)
    {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ}
    (ha : 0<a) (hm : (a+1)%6≠0) (h : Flank x (a+1) a t) :
    L≤t ∧ (a%2=0 → L+3≤t) ∧ (L=t → (a+1)%12=4) := by
  have hh : 5≤a := by
    by_contra! ho
    apply D p.least h
    interval_cases a
    · exact ⟨1,0,by decide⟩
    · exact ⟨4,0,by decide⟩
    · exact ⟨1,4,by decide⟩
    · exact ⟨3,1,by decide⟩
  by_cases hp : a%2=0
  · have hc : F 1 (a+1)=3*(a/2)+2 := by change T _=_;unfold T;split <;> omega
    have hd : F 1 a=a/2 := by change T _=_;unfold T;split <;> omega
    obtain ⟨ht,hk⟩ := M h hc hd (by omega) (by omega)
    have := S p hk
    exact ⟨by omega,by omega,by omega⟩
  let z := (a+1)/2
  have hc : F 1 (a+1)=z := by change T _=_;unfold z T;split <;> omega
  have hd : F 1 a=3*z-1 := by change T _=_;unfold z T;split <;> omega
  have hz : z*2=a+1 := by unfold z;omega
  obtain ⟨ht,hk⟩ := M h hc hd (by omega) (by omega)
  have hc' : Flank x (3*z-1) z (t-1) := Or.symm hk
  by_cases he : z%2=1 ∨ z%3=1
  · have := O p he hc'
    exact ⟨by omega,by omega,by omega⟩
  have := (B p (by omega) hc').1
  exact ⟨by omega,by omega,by omega⟩

theorem flank_adjacent {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ}
    (ha : 0<a) (hm : (a+1)%6≠0) (h : Flank x (a+1) a t) :
    L≤t ∧ (a%2=0 → L+3≤t) ∧ (L=t → (a+1)%12=4) :=
  flank_adjacent_of flank_far flank_move flank_split flank_odd flank_loan p ha hm h

end
end Coverage.Direct
