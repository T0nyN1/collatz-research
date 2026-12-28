import Coverage.BorderSix
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem border_twelve_of (F : type_of% @flank_adjacent) (S : type_of% @border_six)
    {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ}
    (ha : 0<a) (hm : (a+1)%12≠0) (h : Flank x (a+1) a t) :
    L≤t ∧ (a%2=0 → L+3≤t) ∧ (L=t → (a+1)%12=4) := by
  by_cases hb : (a+1)%6=0
  · have := S p (by omega) h
    exact ⟨by omega,by omega,by omega⟩
  exact F p ha hb h

theorem border_twelve {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ}
    (ha : 0<a) (hm : (a+1)%12≠0) (h : Flank x (a+1) a t) :
    L≤t ∧ (a%2=0 → L+3≤t) ∧ (L=t → (a+1)%12=4) :=
  border_twelve_of flank_adjacent border_six p ha hm h

end
end Coverage.Direct
