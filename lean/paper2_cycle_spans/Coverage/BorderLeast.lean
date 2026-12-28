import Coverage.BorderPass
import Coverage.BorderFold
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem border_least_of (P : type_of% @border_twelve) (B : type_of% @border_fold) (E : type_of% @first_even)
    {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ}
    (ha : 0<a) (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ b j r, 0<b ∧ j≤t ∧ j<L ∧ Flank x (b+1) b j ∧
      (b+1)%12=0 ∧ FirstEven b r ∧ F r b%4=2 ∧
      ∀ {z k}, 0<z → Flank x (z+1) z k → j≤k := by
  classical
  have ex : ∃ j, ∃ b, 0<b ∧ Flank x (b+1) b j := ⟨t,a,ha,h⟩
  let j := Nat.find ex
  obtain ⟨b,hb,hv⟩ := Nat.find_spec ex
  have bound {z k : ℕ} (hz : 0<z) (hk : Flank x (z+1) z k) : j≤k :=
    Nat.find_min' ex ⟨z,hz,hk⟩
  have hj := bound ha h
  have hh : Flank x (b+1) b j := hv
  have hm : (b+1)%12=0 := by
    by_contra hc
    have := (P p hb hc hh).1
    omega
  obtain ⟨r,hr⟩ := E b
  refine ⟨b,j,r,hb,hj,by omega,hh,hm,hr,?_,fun hz hk => bound hz hk⟩
  by_contra he
  obtain ⟨hi,hv'⟩ := B hb hm hh hr (by have := hr.1;omega)
  have := bound (by omega : 0<b/2) hv'
  omega

theorem border_least {x v g L : ℕ} (p : Meter x v g L) {a t : ℕ}
    (ha : 0<a) (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ b j r, 0<b ∧ j≤t ∧ j<L ∧ Flank x (b+1) b j ∧
      (b+1)%12=0 ∧ FirstEven b r ∧ F r b%4=2 ∧
      ∀ {z k}, 0<z → Flank x (z+1) z k → j≤k :=
  border_least_of border_twelve border_fold first_even p ha h ht

end
end Coverage.Direct
