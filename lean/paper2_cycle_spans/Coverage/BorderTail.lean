import Coverage.BorderSlide
import Coverage.BorderEven
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem border_tail_of (S : type_of% @border_slide) (M : type_of% @flank_move) (E : type_of% @border_even)
    {x v g L : ℕ} (p : Meter x v g L) {a t d q u : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (he : 2*(4^q*u+1)=3*d+1)
    (h : Flank x (a+1) a t) (hv : (3^q*u+1)%2=0) : L+(3+2*q)≤t := by
  obtain ⟨hy,hz,hc,hm⟩ := S hb hd he
  have h' : Flank x a (a+1) t := Or.symm h
  obtain ⟨ht,hk⟩ := M h' hy hz (by omega) (by omega)
  have := E p hv hm hk
  omega

theorem border_tail {x v g L : ℕ} (p : Meter x v g L) {a t d q u : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (he : 2*(4^q*u+1)=3*d+1)
    (h : Flank x (a+1) a t) (hv : (3^q*u+1)%2=0) : L+(3+2*q)≤t :=
  border_tail_of border_slide flank_move border_even p hb hd he h hv

end
end Coverage.Direct
