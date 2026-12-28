import Coverage.FlankPass
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem border_six_of (M : type_of% @flank_move) (O : type_of% @flank_odd)
    {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ}
    (hb : (a+1)%12=6) (h : Flank x (a+1) a t) : L+1≤t := by
  let z := (a+1)/2
  have hz : 2<z ∧ z%2=1 := by unfold z;omega
  have hc : F 1 (a+1)=z := by change T _=_;unfold z T;split <;> omega
  have hd : F 1 a=3*z-1 := by change T _=_;unfold z T;split <;> omega
  obtain ⟨ht,hk⟩ := M h hc hd hz.1 (by omega)
  have h' : Flank x (3*z-1) z (t-1) := Or.symm hk
  have := O p (Or.inl hz.2) h'
  omega

theorem border_six {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ}
    (hb : (a+1)%12=6) (h : Flank x (a+1) a t) : L+1≤t :=
  border_six_of flank_move flank_odd p hb h

end
end Coverage.Direct
