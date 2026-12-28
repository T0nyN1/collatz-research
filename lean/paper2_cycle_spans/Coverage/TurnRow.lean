import Coverage.TurnGate
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

structure TurnCell (n c p b : ℕ) : Prop where
  width : 0<n
  base : c<2^n
  high : F n (9*c+2)=b
  low : F n c=3*b+2
  fee : odds n (9*c+2)+2=p
  count : odds n c=p+1

theorem turn_row_of (S : type_of% @Coverage.shift)
    {n c p b : ℕ} (h : TurnCell n c p b) (k : ℕ) :
    F n (9*(2^n*k+c)+2)=3^p*k+b ∧ F n (2^n*k+c)=3*(3^p*k+b)+2 := by
  have ht : F n (9*c+2+2^n*(9*k))=F n (9*c+2)+3^odds n (9*c+2)*(9*k) :=
    (S _ _ _).2.2
  have hl : F n (c+2^n*k)=F n c+3^odds n c*k := (S _ _ _).2.2
  rw [←mul_assoc (3^_) 9 k] at ht
  have hs : 3^odds n (9*c+2)*9=3^p := by rw [←h.fee,pow_add];ring
  rw [hs,h.high] at ht
  rw [h.low,h.count,pow_succ] at hl
  rw [show 9*(2^n*k+c)+2=9*c+2+2^n*(9*k) by ring,ht,add_comm (2^n*k) c,hl]
  constructor <;> ring

theorem turn_row {n c p b : ℕ} (h : TurnCell n c p b) (k : ℕ) :
    F n (9*(2^n*k+c)+2)=3^p*k+b ∧ F n (2^n*k+c)=3*(3^p*k+b)+2 :=
  turn_row_of Coverage.shift h k

end
end Coverage.Direct
