import Coverage.ContactSide
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem contact_limit_of (B : type_of% @contact_side) (S : type_of% @contact_scale)
    {x v g L : ℕ} (p : Meter x v g L) {i j : ℕ}
    (hi : 0 < i) (hj : 0<j)
    (h : F i (9*v+2)+1=F j v ∨ F j v+1=F i (9*v+2)) :
    F i (9*v+2)+1=F j v ∧ F j v%12=0 ∧ v=2^j*F j v ∧ v%24=0 ∧ j+4 ≤ i := by
  obtain ⟨hu,hv⟩ := S (9*v+2) i
  have he : F i (9*v+2)+1=F j v := by
    rcases h with h|h
    · exact h
    have := B p hi hj (a:=F j v) (Or.inl ⟨h.symm,rfl⟩)
    have := (hv (by omega)).2
    omega
  have hm := B p hi hj (a:=F i (9*v+2)) (Or.inr ⟨rfl,he.symm⟩)
  rw [he] at hm
  have hz := ((S v j).2 (by omega)).1
  refine ⟨he,hm,hz,?_,?_⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1≤j from hj)
    rw [hz,hk,pow_add,pow_one,mul_assoc]
    have hl : 12 ∣ 2^k*F (1+k) v := dvd_mul_of_dvd_right
      (Nat.dvd_of_mod_eq_zero (by rwa [←hk])) _
    omega
  by_contra! ho
  have hle := Nat.pow_le_pow_right (by decide : 0<2) (show i≤j+3 by omega)
  have hh := Nat.mul_le_mul hle he.le 
  rw [pow_add,show (2:ℕ)^3=8 by decide] at hh
  have hs : 2^i*F i (9*v+2)≤8*v := by
    calc
      _ ≤ 2^i*(F i (9*v+2)+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_comm (2^j) 8,mul_assoc 8,←hz] at hh;exact hh
  omega

theorem contact_limit {x v g L : ℕ} (p : Meter x v g L) {i j : ℕ}
    (hi : 0 < i) (hj : 0<j)
    (h : F i (9*v+2)+1=F j v ∨ F j v+1=F i (9*v+2)) :
    F i (9*v+2)+1=F j v ∧ F j v%12=0 ∧ v=2^j*F j v ∧ v%24=0 ∧ j+4 ≤ i :=
  contact_limit_of contact_side contact_scale p hi hj h

end
end Coverage.Direct
