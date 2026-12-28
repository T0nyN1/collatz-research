import FirstMerge.Score
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 512
namespace FirstMerge
open Collatz InverseOpt InverseBudget Finset

variable {x y t r p : ℕ}

def Cert (x : ℕ) : Prop :=
  ∃ (I : Finset ℕ) (A E : ℕ → ℕ), Family x I A E ∧
    scale x*210240 < ∑ i ∈ I, score x i (A i) (E i)

theorem Cert.repeat (c : Cert x) (h : 0<x) : ¬Fresh x := by
  rintro inj
  obtain ⟨I,A,E,f,gt⟩ := c
  exact gt.not_ge (f.total inj h)

theorem odds_add (x u v : ℕ) : odds (u+v) x=odds u x+odds v (F u x) := by
  induction v with
  | zero => simp [odds]
  | succ v ih =>
    rw [←Nat.add_assoc,odds,ih,odds,Nat.add_assoc]
    change _ + (_ + F (u+v) x%2)=_
    rw [addF]

theorem some_odd (x : ℕ) (h : 0<x) : ∃ j, F j x%2=1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases o : x%2=1
    · exact ⟨0,o⟩
    have l : T x=x/2 := by unfold T; split <;> omega
    obtain ⟨i,e⟩ := ih (T x) (by omega) (posT h)
    exact ⟨i+1,e⟩

theorem periodic_odd (hx : 0<x) (rep : ¬Fresh x) :
    ∃ t p, 0<p ∧ F t x%2=1 ∧ F p (F t x)=F t x := by
  unfold Fresh Function.Injective at rep
  push Not at rep
  obtain ⟨u,v,e,ne⟩ := rep
  have choose : ∃ i j, i<j ∧ F i x=F j x := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨u,v,l,e⟩
    · exact ⟨v,u,l,e.symm⟩
  obtain ⟨i,j,l,eq⟩ := choose
  obtain ⟨k,o⟩ := some_odd _ (posF hx i)
  refine ⟨i+k,j-i,by omega,by rwa [addF],?_⟩
  rw [←addF,show i+k+(j-i)=j+k by omega]
  exact (follow eq k).symm

theorem cycle_ratio (po : 0<p) (oy : y%2=1) (eq : F p y=y) :
    3^odds p y < 2^p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero po.ne'
  rw [Nat.succ_eq_add_one,Nat.add_comm n 1] at eq ⊢
  rw [odds_add]
  have v : odds 1 y=1 := by simpa [odds] using oy
  rw [v,pow_add,pow_one,pow_add,pow_one]
  have step : 2*(F 1 y)=3*y+1 := by change 2*T y=_; unfold T; split <;> omega
  have aux := base_growth n (F 1 y)
  rw [addF] at eq
  rw [eq] at aux
  apply Nat.lt_of_mul_lt_mul_right (a:=y)
  calc
    _ = 3^odds n (F 1 y)*(3*y) := by ring
    _ < 3^odds n (F 1 y)*(2*F 1 y) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 2*(3^odds n (F 1 y)*F 1 y) := by ring
    _ ≤ 2*(2^n*y) := Nat.mul_le_mul_left _ aux
    _ = _ := by ring

theorem laps (y p n : ℕ) (e : F p y=y) :
    F (n*p) y=y ∧ odds (n*p) y=n*odds p y := by
  induction n with
  | zero => simp [odds,F]
  | succ n ih => rw [Nat.succ_mul,odds_add,addF,ih.1,ih.2,e,Nat.succ_mul]; simp

theorem amplify {a b : ℕ} (pb : 0<b) (ab : b<a) (K : ℕ) :
    ∃ n : ℕ, K*b^n<a^n := by
  have step (n : ℕ) : (b+n)*b^n ≤ b*a^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ]
      calc
        _ = ((b+n)*b)*b^n + b*b^n := by ring
        _ ≤ (b+n)*b^n*b+(b+n)*b^n := by
          have := Nat.mul_le_mul_right (b^n) (show b≤b+n by omega)
          nlinarith only [this]
        _ = (b+n)*b^n*(b+1) := by ring
        _ ≤ b*a^n*a := Nat.mul_le_mul ih ab
        _ = _ := by ring
  refine ⟨b*K,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=b)
  rw [← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (by omega : b*K<b+b*K) (by positivity)).trans_le (step _)

theorem odd_side (o : F t x%2=1) : Branch x t (2*F (t+1) x) 0 := by
  constructor
  · change T (2*F (t+1) x)=_
    have h (z : ℕ) : T (2*z)=z := by unfold T; split <;> omega
    exact h _
  · change 2*F (t+1) x≠F t x
    omega

theorem periodic_gain (hx : 0<x) (rep : ¬Fresh x) (K : ℕ) :
    ∃ i, Branch x i (2*F (i+1) x) 0 ∧ (K:ℚ)<score x i (2*F (i+1) x) 0 := by
  obtain ⟨t,p,hp,o,e⟩ := periodic_odd hx rep
  have lt := cycle_ratio hp o e
  obtain ⟨n,l⟩ := amplify (by positivity) lt (K*3^(odds t x)*3)
  let i := t+n*p
  obtain ⟨ev,evn⟩ := laps _ _ n e
  have oi : F i x%2=1 := by unfold i; rwa [addF,ev]
  have h : odds (i+1) x=odds t x+n*odds p (F t x)+1 := by
    change odds i x+F i x%2=_
    rw [oi]; unfold i; rw [odds_add,evn]
  have pow : K*3^odds (i+1) x<2^i := by
    rw [h,pow_add,pow_one,pow_add]
    unfold i
    rw [pow_add (2:ℕ),mul_comm n p,mul_comm n (odds p (F t x)),pow_mul,pow_mul]
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (show 0<2^t by positivity))
    convert l using 1
    ring
  refine ⟨i,odd_side oi,?_⟩
  have z : odds 1 (2*F (i+1) x)=0 := by simp [odds]
  unfold score
  rw [z,pow_zero,mul_one,pow_succ (2:ℚ),pow_one]
  apply (lt_div_iff₀ (by positivity)).mpr
  have v : (K:ℚ)*3^odds (i+1) x < 2^i := by exact_mod_cast pow
  rw [←mul_assoc]
  exact mul_lt_mul_of_pos_right v (by decide)

theorem criterion (hx : 0<x) : Cert x ↔ ¬Fresh x := by
  refine ⟨fun c => c.repeat hx,?_⟩
  intro rep
  let K := 2^331*x*210240
  obtain ⟨i,r,t⟩ := periodic_gain hx rep K
  refine ⟨{i},fun _ => 2*F (i+1) x,fun _ => 0,?_,?_⟩
  · intro j hj; rw [mem_singleton.mp hj]; exact r
  · rw [sum_singleton]
    simpa only [scale,K,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using t

#print axioms periodic_gain
#print axioms criterion
end FirstMerge
