import Coverage.PivotCore
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem pivot_close_of (B : type_of% @pivot_bound)
    {x v g L : ℕ} (p : Meter x v g L) {a t d : ℕ}
    (hb : a+1=4*d) (hd : d%6=3)
    (h : Flank x (a+1) a t) (hh : 128 ∣ 3*d-1) : L≤t := by
  by_contra! ht
  obtain ⟨q,f,_,_,hq,hf,he,_⟩ := B p hb hd h ht
  interval_cases q <;> norm_num at he <;> omega

theorem pivot_close {x v g L : ℕ} (p : Meter x v g L) {a t d : ℕ}
    (hb : a+1=4*d) (hd : d%6=3)
    (h : Flank x (a+1) a t) (hh : 128 ∣ 3*d-1) : L≤t :=
  pivot_close_of pivot_bound p hb hd h hh

end
end Coverage.Direct
