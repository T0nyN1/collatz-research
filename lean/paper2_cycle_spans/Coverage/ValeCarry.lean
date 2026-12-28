import Coverage.ArcLimit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Nat

theorem vale_carry {m d : ℕ} (hd : 0 < d) (h : d ≤ m%d+(5*m)%d) :
    (d ≤ (15*m)%d+(15*m)%d ∨ d ≤ (5*m)%d+(10*m)%d) ∧
    (5*m < d → d ≤ (15*m)%d+(15*m)%d ∧ d ≤ (5*m)%d+(10*m)%d) := by
  have hm := Nat.mod_lt m hd
  constructor
  · by_contra! hn
    have h3 : (15*m)%d = (5*m)%d+(10*m)%d := by
      rw [←Nat.add_mod_of_add_mod_lt hn.2,show 5*m+10*m=15*m by omega]
    have h2 : (10*m)%d = (5*m)%d+(5*m)%d := by
      rw [←Nat.add_mod_of_add_mod_lt (by omega : (5*m)%d+(5*m)%d<d),
        show 5*m+5*m=10*m by omega]
    have h5 : (5*m)%d = 5*(m%d)-4*d := by
      have h' : 4*d ≤ 5*(m%d) := by omega
      calc
        _ = (5*(m%d))%d := (Nat.mul_mod_mod _ _ _).symm
        _ = (5*(m%d)-4*d)%d := by
          rw [Nat.mod_eq_sub_mod (show d ≤ 5*(m%d) by omega),
            Nat.mod_eq_sub_mod (show d ≤ 5*(m%d)-d by omega),
            Nat.mod_eq_sub_mod (show d ≤ 5*(m%d)-d-d by omega),
            Nat.mod_eq_sub_mod (show d ≤ 5*(m%d)-d-d-d by omega)]
          congr 1;omega
        _ = _ := Nat.mod_eq_of_lt (by omega)
    omega
  intro hv
  rw [Nat.mod_eq_of_lt hv] at h ⊢
  have hu : d ≤ 6*m := by have := Nat.mod_le m d;omega
  have h2 : 10*m%d=10*m-d := by
    rw [Nat.mod_eq_sub_mod (show d ≤ 10*m by omega),Nat.mod_eq_of_lt (by omega)]
  have h3 : 15*m%d=15*m-d-d := by
    rw [Nat.mod_eq_sub_mod (show d ≤ 15*m by omega),
      Nat.mod_eq_sub_mod (show d ≤ 15*m-d by omega),Nat.mod_eq_of_lt (by omega)]
  omega
end
end Coverage.Direct
