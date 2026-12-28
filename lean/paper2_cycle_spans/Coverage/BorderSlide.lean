import Coverage.BorderPair
import Coverage.BorderDuo
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem border_slide_of (D : type_of% @border_duo) (P : type_of% @border_pair)
    {a d q u : ℕ} (hb : a+1=4*d)
    (hd : d%6=3) (he : 2*(4^q*u+1)=3*d+1) :
    F (3+2*q) a=3*(3^q*u+1)-2 ∧ F (3+2*q) (a+1)=3^q*u+1 ∧
    4≤3^q*u+1 ∧ (3^q*u+1)%3≠0 := by
  have go (q u : ℕ) :
      F (2*q) (3*(4^q*u+1)-2)=3*(3^q*u+1)-2 ∧
      F (2*q) (4^q*u+1)=3^q*u+1 := by
    induction q generalizing u with
    | zero => simp
    | succ q ih =>
      rw [pow_succ',mul_assoc,Nat.mul_succ,Nat.add_comm _ 2,addF 2,addF 2,
        (D (4^q*u)).1,(D (4^q*u)).2,mul_left_comm 3 (4^q),pow_succ,mul_assoc]
      exact ih (3*u)
  obtain ⟨ha,hc,hz,hm⟩ := P hb hd he
  rw [addF 3,addF 3,ha,hc]
  refine ⟨(go q u).1,(go q u).2,?_⟩
  cases q with
  | zero => simpa using (show 4≤4^0*u+1 ∧ (4^0*u+1)%3≠0 by omega)
  | succ q =>
    have hu : 1≤u := by by_contra! h;rw [show u=0 by omega,mul_zero] at hz;omega
    have := Nat.mul_pos (by positivity : 0<3^q) hu
    rw [pow_succ',mul_assoc];omega

theorem border_slide {a d q u : ℕ} (hb : a+1=4*d)
    (hd : d%6=3) (he : 2*(4^q*u+1)=3*d+1) :
    F (3+2*q) a=3*(3^q*u+1)-2 ∧ F (3+2*q) (a+1)=3^q*u+1 ∧
    4≤3^q*u+1 ∧ (3^q*u+1)%3≠0 :=
  border_slide_of border_duo border_pair hb hd he

end
end Coverage.Direct
