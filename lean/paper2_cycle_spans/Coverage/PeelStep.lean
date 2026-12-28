import Coverage.PeelRun
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem peel_step_of (R : type_of% @peel_run) (S : type_of% @Coverage.shift)
    {c d e k : ℕ} (ht : F d c=1 ∨ F d c=2)
    (he : 0<e) (hk : 0<k) :
    F (2*e+d) (c+2^d*4^e*k)=F d (c+2^d*3^e*k) ∧
    2<F d (c+2^d*3^e*k) := by
  obtain ⟨hr,ho⟩ := R ht e
  have hh : F (d+2*e) c=F d c := by rw [addF];exact hr
  have hw : odds (d+2*e) c=odds d c+e := by
    rw [Coverage.odds_join]
    exact congrArg (_+·) ho
  have hs := (S (d+2*e) c k).2.2
  change F (d+2*e) _=F (d+2*e) c+_ at hs
  have hi := (S d c (3^e*k)).2.2
  change F d _=F d c+_ at hi
  rw [add_comm (2*e),show 2^d*4^e*k=2^(d+2*e)*k by
    rw [pow_add,pow_mul];norm_num, mul_assoc (2^d) (3^e),hi,hs,hh,hw,pow_add,mul_assoc]
  refine ⟨rfl,?_⟩
  have h₁ : 3≤3^e := Nat.pow_le_pow_right (by decide : 0<3) he
  have h₂ : 3≤3^e*k := le_trans h₁ (Nat.le_mul_of_pos_right _ hk)
  have h₃ : 3≤3^odds d c*(3^e*k) :=
    le_trans h₂ (Nat.le_mul_of_pos_left _ (by positivity))
  omega

theorem peel_step {c d e k : ℕ} (ht : F d c=1 ∨ F d c=2)
    (he : 0<e) (hk : 0<k) :
    F (2*e+d) (c+2^d*4^e*k)=F d (c+2^d*3^e*k) ∧
    2<F d (c+2^d*3^e*k) :=
  peel_step_of peel_run Coverage.shift ht he hk

end
end Coverage.Direct
