import FirstMerge.Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace FirstMerge
open Collatz InverseOpt InverseBudget

variable {x N t a s b L n i e : ℕ}

theorem odd_cap (s a : ℕ) : odds s a≤s := by
  induction s with
  | zero => simp [odds]
  | succ s ih => rw [odds]; omega

theorem maximal (s a : ℕ) :
    2^odds s a*(F s a+1) ≤ 3^odds s a*(a+1) := by
  induction s with
  | zero => simp [F,odds]
  | succ s ih =>
    have single (y : ℕ) : 2^(y%2)*(T y+1) ≤ 3^(y%2)*(y+1) := by
      by_cases even : y%2=0
      · simp [T,even]; omega
      · rw [show y%2=1 by omega,pow_one,pow_one]
        unfold T; split <;> omega
    rw [odds,pow_add,pow_add]
    have step : F (s+1) a=T (F s a) := orbit_succ' _ _ _
    rw [step]
    change 2^odds s a*2^(F s a%2)*(T (F s a)+1)≤3^odds s a*3^(F s a%2)*(a+1)
    calc
      _ = 2^odds s a*(2^(F s a%2)*(T (F s a)+1)) := by ring
      _ ≤ 2^odds s a*(3^(F s a%2)*(F s a+1)) := Nat.mul_le_mul_left _ (single _)
      _ = 3^(F s a%2)*(2^odds s a*(F s a+1)) := by ring
      _ ≤ 3^(F s a%2)*(3^odds s a*(a+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem limited (h : odds s a≤t) : 2^t*(F s a+1) ≤ 3^t*(a+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,mul_right_comm,mul_right_comm (3^_)]
  exact Nat.mul_le_mul (maximal s a) (Nat.pow_le_pow_left (by decide) _)

theorem run (form : x+1=2^N) (ht : t≤N) :
    F t x+1=3^t*2^(N-t) ∧ odds t x=t := by
  induction t with
  | zero => simpa [F,odds] using form
  | succ t ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    rw [show N-t=N-(t+1)+1 by omega,pow_succ,←mul_assoc] at p
    have o : F t x%2=1 := by omega
    constructor
    · have step : F (t+1) x=T (F t x) := orbit_succ' _ _ _
      have u : 2*(T (F t x)+1)=3*(F t x+1) := by unfold T; split <;> omega
      rw [step,pow_succ]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      rw [u,p]
      ring
    · rw [odds,q]; exact congrArg (t+·) o

theorem no_smaller (form : x+1=2^N) (ht : t≤N) (j : F s a=F t x)
    (low : odds s a≤t) : x≤a := by
  have h := limited low
  rw [j,(run form ht).1,←mul_assoc,mul_comm (2^t),mul_assoc,←pow_add,
    Nat.add_sub_of_le ht,←form] at h
  have c := Nat.le_of_mul_le_mul_left h (by positivity)
  omega

theorem filtered (form : x+1=2^N) (hn : 2≤N) : Candidate x := by
  have lo := Nat.pow_le_pow_right (by decide : 0<2) hn
  have z : 2^N=2^(N-2)*4 := by
    calc
      _ = 2^((N-2)+2) := by rw [Nat.sub_add_cancel hn]
      _ = _ := by rw [pow_add]; rfl
  have r (m : ℕ) : 2^m%3≠0 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have u := r N
  refine ⟨by omega,by omega,by omega,?_⟩
  intro t a s h j low
  have ht : t≤N := by
    by_contra! lt
    have := Nat.pow_le_pow_right (by decide : 0<2) lt.le
    omega
  exact no_smaller form ht j low


theorem separation (cut : b+2*(L+5*n+1)≤N) :
    32^n*2^(N+L)*3^b < 3^N*2^b := by
  let q := L+5*n+1
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le cut
  have a1 : 2^(2*q+r+L+5*n) < 3^(2*q+r) := by
    calc
      _ ≤ 2^(3*q+r) := Nat.pow_le_pow_right (by decide) (by unfold q; omega)
      _ = 8^q*2^r := by rw [pow_add,pow_mul]; rfl
      _ < 9^q*3^r := Nat.mul_lt_mul_of_lt_of_le
        (Nat.pow_lt_pow_left (by decide) (by unfold q; omega))
        (Nat.pow_le_pow_left (by decide) r) (by positivity)
      _ = _ := by rw [pow_add (3:ℕ) (2*q),pow_mul]; rfl
  rw [show N=b+(2*q+r) by unfold q; omega]
  calc
    _ = (2^b*3^b)*2^(2*q+r+L+5*n) := by
      rw [show (32:ℕ)=2^5 by decide,←pow_mul,pow_add (2:ℕ) _ L,pow_add (2:ℕ) b,
        pow_add (2:ℕ) _ (5*n),pow_add (2:ℕ) _ L]
      ring
    _ < (2^b*3^b)*3^(2*q+r) := Nat.mul_lt_mul_of_pos_left a1 (by positivity)
    _ = _ := by rw [pow_add (3:ℕ) b]; ring

theorem late_odds (form : x+1=2^N) (late : N≤t) : N≤odds t x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le late
  rw [odds_add,(run form le_rfl).2]; omega

theorem high_prefix (form : x+1=2^N) (cut : b+2*(L+5*n+1)≤N)
    (late : N≤t) (top : t≤N+L) :
    32^n*3^b*(x+1)<2^b*(F t x+1) := by
  have w : 3^N≤2^L*(F t x+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le late
    have h := base_growth j (F N x)
    have p : 1≤3^odds j (F N x) := Nat.one_le_pow _ _ (by decide)
    have y := (Nat.le_mul_of_pos_left (F N x) p).trans h
    rw [addF]
    have z := (run form (le_refl N)).1
    rw [Nat.sub_self,pow_zero,mul_one] at z
    rw [←z]
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
      (show j≤L by omega)))
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add y (Nat.one_le_pow _ _ (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^L)
  calc
    _ = 32^n*2^(N+L)*3^b := by rw [form,pow_add]; ring
    _ < 3^N*2^b := separation cut
    _ ≤ 2^L*(F t x+1)*2^b := Nat.mul_le_mul_right _ w
    _ = _ := by ring

theorem price (form : x+1=2^N) (cut : b+2*(L+5*n+1)≤N)
    (late : N≤t) (top : t≤N+L) (eq : F s a=F t x) (lim : odds s a≤b) :
    32^n*(x+1) < a+1 := by
  have h := limited lim
  rw [eq] at h
  apply Nat.lt_of_mul_lt_mul_left (a:=3^b)
  rw [←mul_assoc,mul_comm (3^b)]
  exact (high_prefix form cut late top).trans_le h

theorem blind (form : x+1=2^N) (cut : b+2*(L+5*n+1)≤N)
    (late : N ≤ i+1) (top : i+1≤N+L) (lim : odds (e+1) a≤b) :
    ¬Cheap n x i a e := by
  intro c
  unfold Cheap at c
  apply c.not_gt
  have cut' : odds (e+1) a+2*(L+5*n+1)≤N := by omega
  calc
    _ = 32^n*2^(i+1)*3^odds (e+1) a := by ring
    _ ≤ 32^n*2^(N+L)*3^odds (e+1) a :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) top))
    _ < 3^N*2^odds (e+1) a := separation cut'
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (late_odds form late))
      (Nat.pow_le_pow_right (by decide) (odd_cap _ _))

theorem obstruction (b L n N : ℕ) (cut : b+2*(L+5*n+1)≤N) :
    ∃ x, x+1=2^N ∧ Candidate x ∧ (∀ t≤N+L, x≤F t x) ∧
      ∀ i a e, N ≤ i+1 → i+1≤N+L → Branch x i a e → odds (e+1) a≤b →
        32^n*(x+1) < a+1 ∧ ¬Cheap n x i a e := by
  have f : (2^N-1)+1=2^N := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  refine ⟨_,f,filtered f (by omega),?_,?_⟩
  · intro t u
    rcases le_total t N with v|v
    · exact no_smaller (s:=0) f v rfl (by simp [odds])
    have z := price (b:=0) (n:=0) f (by omega : 0+2*(L+5*0+1)≤N)
      v u (a:=F t (2^N-1)) (s:=0) rfl (by simp [odds])
    simp only [pow_zero,one_mul] at z
    omega
  · intro i a e l u r h
    exact ⟨price f cut l u r.arrival h,blind f cut l u h⟩

#print axioms obstruction
end FirstMerge
