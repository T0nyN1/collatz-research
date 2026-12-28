import Coverage.SevenHalf
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem seven_upper_of (S : type_of% @Coverage.shift)
    {m D u q j : ℕ} (h : SevenData m D u q j) (hd : 2≤D) :
    SpurAt (3*m) (3*(3^(q+1)*j)+2) := by
  have hp : 2≤2^(2*D+3)*u := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤2*D+3)) h.pos
  have ht : 2^(2*D+3)*u≤2*(m+1) := by
    have hz := Nat.mul_le_mul_right (4^D*u) (show 4≤2^D from
      Nat.pow_le_pow_right (by decide : 0<2) hd)
    have he : 2^D*(4^D*u)=8^D*u := by rw [←mul_assoc,←mul_pow,show (2:ℕ)*4=8 by decide]
    rw [he,←h.rise] at hz
    rw [pow_add,pow_mul]
    change 4^D*8*u≤_
    rw [mul_comm _ 8,mul_assoc]
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h.size
  let a := 2^(2*D+3)*u-1
  have ha := (Guard.climb (show a+1=2^(2*D+3)*u by unfold a;omega)).1
  have hl := h.land
  rw [pow_add 4,mul_assoc 2,mul_assoc (4^3)] at hl
  rw [pow_add 3,pow_mul,show (3:ℕ)^2=9 by decide,mul_comm _ (3^3),mul_assoc,hl] at ha
  have he : F (2*D+3) a=26+2^7*(27*(4^t*j)) := by omega
  have hs : F 7 (26+2^7*(27*(4^t*j)))=4^t*(243*j)+2 := by
    have h₁ : F 7 26=2 := by decide
    have h₂ : odds 7 26=2 := by decide
    have eq : F 7 (26+2^7*(27*(4^t*j)))=F 7 26+3^odds 7 26*(27*(4^t*j)) := (S _ _ _).2.2
    rw [eq,h₁,h₂]
    ring
  refine ⟨a,by unfold a;omega,by have := h.lower;unfold a;omega,(2*D+3)+7+2*t,?_⟩
  rw [addF (2*D+3+7),addF (2*D+3),he,hs,alt_plus_two,pow_succ,pow_add]
  ring

theorem seven_upper {m D u q j : ℕ} (h : SevenData m D u q j) (hd : 2≤D) :
    SpurAt (3*m) (3*(3^(q+1)*j)+2) :=
  seven_upper_of Coverage.shift h hd

end
end Coverage.Direct
