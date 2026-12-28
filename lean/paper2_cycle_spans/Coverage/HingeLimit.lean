import Coverage.HingeZone
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem hinge_limit_of (B : type_of% @pivot_core) (Z : type_of% @hinge_zone)
    {x v g L : ℕ} (p : Meter x v g L) {a t d : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ q f w r, ((q=0 ∧ f%18=11) ∨ (q=1 ∧ f%18=5)) ∧
      3*d=4^(q+1)*f+1 ∧ w=3^q*f ∧ w%2=1 ∧
      FirstEven w r ∧ F r w%4=0 ∧ 1≤r ∧ r<261 ∧
      4+2*q≤t ∧ Flank x (9*w+2) (3*w+2) (t-(4+2*q)) := by
  obtain ⟨q,f,w,r,hq,hf,he,hw,ho,hr,hv,h₁,h₂,h₃,h₄⟩ := B p hb hd h ht
  by_cases h : q=2
  · subst q
    have h₅ : w=9*f := hw
    have hu : Flank x (153*9+2+1458*(f/18)) (153*3+2+486*(f/18)) (t-8) := by
      rw [show 153*9+2+1458*(f/18)=9*w+2 by omega,
          show 153*3+2+486*(f/18)=3*w+2 by omega]
      exact h₄
    have hc : L≤t-8+8 := Z p (f/18) hu
    omega
  exact ⟨q,f,w,r,by omega,he,hw,ho,hr,hv,h₁,h₂,h₃,h₄⟩

theorem hinge_limit {x v g L : ℕ} (p : Meter x v g L) {a t d : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ q f w r, ((q=0 ∧ f%18=11) ∨ (q=1 ∧ f%18=5)) ∧
      3*d=4^(q+1)*f+1 ∧ w=3^q*f ∧ w%2=1 ∧
      FirstEven w r ∧ F r w%4=0 ∧ 1≤r ∧ r<261 ∧
      4+2*q≤t ∧ Flank x (9*w+2) (3*w+2) (t-(4+2*q)) :=
  hinge_limit_of pivot_core hinge_zone p hb hd h ht

end
end Coverage.Direct
