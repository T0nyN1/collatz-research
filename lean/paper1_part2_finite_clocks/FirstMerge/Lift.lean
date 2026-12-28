import FirstMerge.Win
import FirstMerge.Mersenne
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600
namespace FirstMerge
open Collatz InverseOpt InverseBudget InverseBarrier

variable {i e x a u v : ℕ}

theorem shift (t x q : ℕ) :
    F t (x+2^t*q)=F t x+3^odds t x*q ∧ odds t (x+2^t*q)=odds t x := by
  induction t generalizing q with
  | zero => simp [F,odds]
  | succ t ih =>
    obtain ⟨f,g⟩ := ih (2*q)
    rw [show 2^(t+1)*q=2^t*(2*q) by ring]
    have one (y b : ℕ) : T (y+2*b)=T y+3^(y%2)*b := by
      by_cases o : y%2=0
      · rw [o,pow_zero]; unfold T; split_ifs <;> omega
      rw [show y%2=1 by omega,pow_one]
      unfold T; split_ifs <;> omega
    have step (z : ℕ) : F (t+1) z=T (F t z) := orbit_succ' _ _ _
    have co (z : ℕ) : odds (t+1) z=odds t z+F t z%2 := rfl
    rw [step,step,co,co,g,f,show 3^odds t x*(2*q)=2*(3^odds t x*q) by ring,one,pow_add]
    exact ⟨by ring,by omega⟩

theorem shifted_parity (i x u : ℕ) :
    F i (x+2^(i+1)*u)%2=F i x%2 := by
  rw [pow_succ,mul_assoc,(shift i x (2*u)).1,
    show 3^odds i x*(2*u)=2*(3^odds i x*u) by ring]
  omega

theorem Branch.lift (r : Branch x i a e)
    (sync : 3^odds (i+1) x*u=3^odds (e+1) a*v) :
    Branch (x+2^(i+1)*u) i (a+2^(e+1)*v) e := by
  constructor
  · rw [(shift _ _ _).1,(shift (i+1) x u).1,r.arrival,sync]
  · intro eq
    have p := congrArg (·%2) eq
    rw [shifted_parity,shifted_parity] at p
    have h : T (F e a)=T (F i x) := by
      have z := r.arrival
      unfold F at z
      rw [orbit_succ',orbit_succ'] at z
      exact z
    apply r.other
    unfold T at h
    split_ifs at h <;> omega

theorem Win.lift (p : 0<x) (w : Win x i a e) (u v : ℕ) :
    Win (x+2^(i+1)*u) i (a+2^(e+1)*v) e := by
  unfold Win at *
  rw [(shift _ x u).2,(shift _ a v).2]
  let y := x+2^(i+1)*u
  let k := odds (i+1) x
  have h : (3*y+1)*x≤(3*x+1)*y := by
    have : x≤y := Nat.le_add_right _ _
    nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a:=x^k)
  calc
    _ = ((3*y+1)*x)^k*2^(e+1) := by rw [mul_pow]; unfold k y; ring
    _ ≤ ((3*x+1)*y)^k*2^(e+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h k)
    _ = (3*x+1)^k*2^(e+1)*y^k := by rw [mul_pow]; ring
    _ < 2^(i+1)*x^k*3^odds (e+1) a*y^k :=
      Nat.mul_lt_mul_of_pos_right w (by unfold y; positivity)
    _ = _ := by unfold k y; ring

theorem progression (p : 0<x) (r : Branch x i a e) (w : Win x i a e)
    (sync : 3^odds (i+1) x*u=3^odds (e+1) a*v) (q : ℕ) :
    Branch (x+2^(i+1)*(u*q)) i (a+2^(e+1)*(v*q)) e ∧
    Win (x+2^(i+1)*(u*q)) i (a+2^(e+1)*(v*q)) e :=
  ⟨r.lift (by rw [←mul_assoc,sync,mul_assoc]),w.lift p _ _⟩

theorem early (q : ℕ) : Branch (273+1458*q) 0 (191+1024*q) 9 ∧
    Win (273+1458*q) 0 (191+1024*q) 9 ∧ 191+1024*q<273+1458*q := by
  have r : Branch 273 0 191 9 := ⟨by decide,by decide⟩
  have w : Win 273 0 191 9 := by unfold Win; decide
  have h := progression (u:=729) (v:=1) (by decide : 0<273) r w (by decide) q
  rw [←mul_assoc (2^(0+1)) 729,one_mul] at h
  exact ⟨h.1,h.2,by omega⟩

theorem exponents (j : ℕ) : ∃ q, 2^(20+486*j)=274+1458*q := by
  induction j with
  | zero => exact ⟨719,by decide⟩
  | succ j ih =>
    obtain ⟨q,h⟩ := ih
    obtain ⟨d,hd⟩ : ∃ d : ℕ, 2^486=1+729*d :=
      ⟨(2^486-1)/729,by decide⟩
    refine ⟨q+137*d+729*q*d,?_⟩
    rw [show 20+486*(j+1)=20+486*j+486 by ring,pow_add,h,hd]
    ring

/-- A whole subfamily of the long-window obstruction admits an immediate
    certificate, before the primary path has lost any height. -/
theorem bypass (j : ℕ) :
    ∃ x, x+1=2^(20+486*j) ∧ Candidate x ∧
      ∃ a, a<x ∧ Branch x 0 a 9 ∧ Win x 0 a 9 := by
  obtain ⟨q,h⟩ := exponents j
  have f : 273+1458*q+1=2^(20+486*j) := by omega
  have z := early q
  exact ⟨_,f,filtered f (by omega),_,z.2.2,z.1,z.2.1⟩

#print axioms progression
#print axioms bypass
end FirstMerge
