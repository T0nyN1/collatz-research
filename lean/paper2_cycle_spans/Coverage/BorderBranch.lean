import Coverage.BorderTail
import Coverage.BorderRebase
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

set_option maxRecDepth 4096 in
theorem border_branch_of (S : type_of% @border_slide) (M : type_of% @flank_move) (D : type_of% @flank_far) (R : type_of% @border_rebase) (B : type_of% @stack_fork) (E : type_of% @flow_order_even)
    {x v g L : ℕ} (p : Meter x v g L) {a t d q u : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (he : 2*(4^q*u+1)=3*d+1)
    (h : Flank x (a+1) a t) {w r : ℕ}
    (hw : 3^q*u+1=2*w+1) (ho : w%2=1) (hr : FirstEven w r) :
    4+2*q≤t ∧ Flank x (9*w+2) (3*w+2) (t-(4+2*q)) ∧
      (F r w%4=2 → L+(4+2*q)≤t) := by
  obtain ⟨hy,hz,hc,hm⟩ := S hb hd he
  have h' : Flank x a (a+1) t := Or.symm h
  have ht : F (4+2*q) a=9*w+2 := by
    rw [show 4+2*q=3+2*q+1 by omega,addF (3+2*q),hy,hw]
    change T _=_
    unfold T;split <;> omega
  have hu : F (4+2*q) (a+1)=3*w+2 := by
    rw [show 4+2*q=3+2*q+1 by omega,addF (3+2*q),hz,hw]
    change T _=_
    unfold T;split <;> omega
  obtain ⟨hi,hk⟩ := M h' ht hu (by omega) (by omega)
  refine ⟨hi,hk,?_⟩
  intro he₂
  have hl : 9≤w := by
    by_contra! h₀
    apply D p.least hk
    rcases show w=3 ∨ w=5 ∨ w=7 by omega with rfl|rfl|rfl
    · exact ⟨3,0,by decide⟩
    · exact ⟨60,3,by decide⟩
    exact ⟨13,5,by decide⟩
  have eq := ((B hr).resolve_left (by intro h;have := h.1;omega)).2
  have hh := R hk eq (by rw [eq];exact E hl hr)
  rcases hh with ⟨h,e⟩|⟨h,e⟩
  · have := p.first (w:=w) (Or.inl ⟨h,rfl⟩) e;omega
  have := p.first (w:=w) (Or.inr ⟨h,rfl⟩) e;omega

theorem border_branch {x v g L : ℕ} (p : Meter x v g L) {a t d q u : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (he : 2*(4^q*u+1)=3*d+1)
    (h : Flank x (a+1) a t) {w r : ℕ}
    (hw : 3^q*u+1=2*w+1) (ho : w%2=1) (hr : FirstEven w r) :
    4+2*q≤t ∧ Flank x (9*w+2) (3*w+2) (t-(4+2*q)) ∧
      (F r w%4=2 → L+(4+2*q)≤t) :=
  border_branch_of border_slide flank_move flank_far border_rebase stack_fork flow_order_even p hb hd he h hw ho hr

end
end Coverage.Direct
