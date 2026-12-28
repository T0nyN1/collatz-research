import Coverage.RecutStart
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem recut_pick_of (B : type_of% @border_least) (C : type_of% @Guard.climb)
    {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ} (ha : 0<a)
    (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ J s d, J≤t ∧ J<L ∧ Recut x J s d := by
  obtain ⟨b,J,s,hb,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := B p ha h ht
  obtain ⟨d,hd⟩ := odd_power b s h₅.2
  have he := (C hd).1
  have ho : d%2=1 := by
    by_contra hh
    have : 2 ∣ 3^s*d := dvd_mul_of_dvd_right (by omega) _
    omega
  have hdiv : 3 ∣ d := ((by decide : Nat.Coprime 3 2).pow_right s).dvd_of_dvd_mul_left
    (by rw [←hd];omega)
  have hs : 2≤s := by
    by_contra! hh
    interval_cases s <;> norm_num at hd <;> omega
  refine ⟨J,s,d,h₁,h₂,h₇,hs,by omega,?_,by omega⟩
  rw [←hd,Nat.add_sub_cancel]
  exact Or.symm h₃

theorem recut_pick {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ} (ha : 0<a)
    (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ J s d, J≤t ∧ J<L ∧ Recut x J s d :=
  recut_pick_of border_least Guard.climb p ha h ht

end
end Coverage.Direct
