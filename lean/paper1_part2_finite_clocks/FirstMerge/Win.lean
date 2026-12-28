import FirstMerge.Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace FirstMerge
open Collatz InverseOpt InverseBudget InverseBarrier

variable {x i e a t : ℕ}

/-- The test compares two words using their counts only, with an allowance
    for every odd step of the primary word. -/
def Win (x i a e : ℕ) : Prop :=
  (3*x+1)^odds (i+1) x*2^(e+1) < 2^(i+1)*x^odds (i+1) x*3^odds (e+1) a

def Witness (x : ℕ) : Prop := ∃ i a e, Branch x i a e ∧ Win x i a e

theorem envelope (high : ∀ j<t, x≤F j x) :
    2^t*x^odds t x*F t x ≤ (3*x+1)^odds t x*x := by
  induction t with
  | zero => simp [F,odds]
  | succ t ih =>
    specialize ih (fun j h => high j (by omega))
    have lo := high t (by omega)
    have step : F (t+1) x=T (F t x) := orbit_succ' _ _ _
    rw [step,odds,pow_succ]
    change 2^t*2*x^(odds t x+F t x%2)*T (F t x) ≤ (3*x+1)^(odds t x+F t x%2)*x
    by_cases o : F t x%2=0
    · rw [o,Nat.add_zero]
      have h : 2*T (F t x)=F t x := by unfold T; split <;> omega
      rw [show 2^t*2*x^odds t x*T (F t x)=2^t*x^odds t x*(2*T (F t x)) by ring,h]
      exact ih
    rw [show F t x%2=1 by omega,pow_succ x,pow_succ (3*x+1)]
    have h : 2*T (F t x)=3*F t x+1 := by unfold T; split <;> omega
    calc
      _ = 2^t*x^odds t x*(x*(2*T (F t x))) := by ring
      _ ≤ 2^t*x^odds t x*((3*x+1)*F t x) :=
        Nat.mul_le_mul_left _ (by rw [h]; nlinarith)
      _ = 2^t*x^odds t x*F t x*(3*x+1) := by ring
      _ ≤ (3*x+1)^odds t x*x*(3*x+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem reduce (p : 0<x) (r : Branch x i a e) (w : Win x i a e) :
    a<x ∨ ∃ j < i+1, F j x<x := by
  by_contra! h
  have v := base_growth (e+1) a
  rw [r.arrival] at v
  unfold Win at w
  apply (Nat.mul_lt_mul_of_pos_right w p).not_ge
  calc
    _ = 2^(i+1)*x^odds (i+1) x*(3^odds (e+1) a*x) := by ring
    _ ≤ 2^(i+1)*x^odds (i+1) x*(2^(e+1)*F (i+1) x) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ h.1).trans v)
    _ = 2^(i+1)*x^odds (i+1) x*F (i+1) x*2^(e+1) := by ring
    _ ≤ (3*x+1)^odds (i+1) x*x*2^(e+1) := Nat.mul_le_mul_right _ (envelope h.2)
    _ = _ := by ring

theorem win_of_one (p : 1<x) (hit : F t x=1) : Witness x := by
  have h : F 2 (F t x)=F t x := by rw [hit]; rfl
  obtain ⟨n,u⟩ := amplify (a:=4*x) (b:=3*x+1) (by omega) (by omega)
    ((3*x+1)^(odds t x+1))
  have ev := laps _ _ n h
  let i := t+n*2
  have o : F i x%2=1 := by unfold i; rw [addF,ev.1,hit]
  have count : odds (i+1) x=odds t x+1+n := by
    change odds i x+F i x%2=_
    rw [o]; unfold i; rw [odds_add,ev.2,hit,show odds 2 1=1 by rfl]; omega
  refine ⟨i,2*F (i+1) x,0,odd_side o,?_⟩
  have z : odds 1 (2*F (i+1) x)=0 := by simp [odds]
  unfold Win
  rw [count,z,pow_zero,mul_one,pow_one,pow_succ (2:ℕ)]
  have q : (3*x+1)^(odds t x+1+n) < 2^i*x^(odds t x+1+n) := by
    rw [pow_add (3*x+1) _ n,pow_add x _ n]
    apply u.trans_le
    unfold i
    rw [mul_pow,pow_add (2:ℕ),mul_comm n 2,pow_mul]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity))
      (Nat.le_mul_of_pos_left _ (by positivity))
  convert Nat.mul_lt_mul_of_pos_right q (by decide : 0<2) using 1
  ring

theorem least_no_win (b : LeastBad x) : ¬Witness x := by
  rintro ⟨i,a,e,r,w⟩
  rcases reduce b.1.1 r w with l|⟨j,_,l⟩
  · exact l.not_ge (b.2 _ (bad_orig (E:=e+1) (by rw [r.arrival]; exact b.1.along _)))
  exact l.not_ge (b.2 _ (b.1.along j))

theorem unified : AllReachOne ↔ ∀ x, Candidate x → Witness x := by
  classical
  constructor
  · intro a x c
    obtain ⟨t,h⟩ := short_of_all a (Nat.zero_lt_of_lt c.1)
    exact win_of_one c.1 h
  · intro w x p
    by_contra! u
    have ex : ∃ z, Bad z :=
      ⟨x,p,fun t e => by obtain ⟨n,h⟩ := ordinary_of_short t e; exact u n h⟩
    have b : LeastBad (Nat.find ex) := ⟨Nat.find_spec ex,fun _ => Nat.find_min' ex⟩
    exact least_no_win b (w _ (least_candidate b))

#print axioms unified
end FirstMerge
