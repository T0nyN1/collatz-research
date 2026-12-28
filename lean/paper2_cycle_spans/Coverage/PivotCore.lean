import Coverage.PivotBound
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem pivot_core_of (B : type_of% @pivot_bound)
    {x v g L : ℕ} (p : Meter x v g L) {a t d : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ q f w r, ((q=0 ∧ f%9=2) ∨ (q=1 ∧ f%9=5) ∨ (q=2 ∧ f%9=8)) ∧
      f%2=1 ∧ 3*d=4^(q+1)*f+1 ∧ w=3^q*f ∧ w%2=1 ∧
      FirstEven w r ∧ F r w%4=0 ∧ 1≤r ∧ r<261 ∧
      4+2*q≤t ∧ Flank x (9*w+2) (3*w+2) (t-(4+2*q)) := by
  obtain ⟨q,f,w,r,hq,hf,he,hu,rest⟩ := B p hb hd h ht
  refine ⟨q,f,w,r,?_,hf,he,hu,rest⟩
  interval_cases q <;> norm_num at he ⊢ <;> omega

theorem pivot_core {x v g L : ℕ} (p : Meter x v g L) {a t d : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ q f w r, ((q=0 ∧ f%9=2) ∨ (q=1 ∧ f%9=5) ∨ (q=2 ∧ f%9=8)) ∧
      f%2=1 ∧ 3*d=4^(q+1)*f+1 ∧ w=3^q*f ∧ w%2=1 ∧
      FirstEven w r ∧ F r w%4=0 ∧ 1≤r ∧ r<261 ∧
      4+2*q≤t ∧ Flank x (9*w+2) (3*w+2) (t-(4+2*q)) :=
  pivot_core_of pivot_bound p hb hd h ht

end
end Coverage.Direct
