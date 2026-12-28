import Coverage.TrioRollOdd
import Coverage.SpurLeast
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

structure AltData (x z M u m k : ℕ) : Prop where
  high : 2 ≤ M
  pos : 0 < u
  low : 2 ≤ m
  odd : k%2=1
  init : z+5=8^M*u
  link : 9^M*u=2*4^m*k+7
  fee : 8^M*u≤4*x

def AltSmall (m : ℕ) : Prop :=
  m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=18 ∨ m=36

def AltFree (x M m k : ℕ) : Prop :=
  2^(m-1)*k≤x ∨ 17*M≤100*m ∨ AltSmall m

def AltVia (x n : ℕ) : Prop := ∃ a, 0<a ∧ a<x ∧ RollHit n a

theorem AltVia.back {x y z : ℕ} (h : AltVia x y) (e : RollHit z y) : AltVia x z := by
  obtain ⟨a,ha,hx,g⟩ := h
  exact ⟨a,ha,hx,e.trans g⟩

theorem AltVia.arrive {x y : ℕ} (h : SpurAt x y) : AltVia x y := by
  obtain ⟨a,ha,hx,j,hj⟩ := h
  exact ⟨a,ha,hx,0,j,hj.symm⟩

theorem alt_plus_two (s k : ℕ) : F (2*s) (4^s*k+2) = 3^s*k+2 := by
  induction s generalizing k with
  | zero => simp [F]
  | succ i ih =>
    have hh (w : ℕ) : F 2 (4*w+2)=3*w+2 := by
      change T (T (4*w+2))=_
      unfold T; split_ifs <;> omega
    rw [Nat.mul_succ,Nat.add_comm _ 2,addF,pow_succ' 4,mul_assoc,hh,
      mul_left_comm 3 (4^i),ih,pow_succ 3,mul_assoc]

theorem alt_companion {m : ℕ} (hm : 2≤m) (k : ℕ) :
    F (2*m) (4^m*k+3) = 3^m*k+2 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hh (w : ℕ) : F 4 (16*w+3)=9*w+2 := by
    change T (T (T (T (16*w+3))))=_
    unfold T; split_ifs <;> omega
  rw [mul_add 2,addF,pow_add 4,mul_assoc,show (2:ℕ)*2=4 by decide,
    show (4:ℕ)^2=16 by decide,hh,mul_left_comm 9 (4^s),
    alt_plus_two,pow_add 3]
  ring

end
end Coverage.Direct
