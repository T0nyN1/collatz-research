import Coverage.LeastFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def oddFan : ℕ → ℕ → ℕ
  | 0, s => s
  | j+1, s => 4 * oddFan j s + 1

theorem odd_fan_value (j s : ℕ) : 3 * oddFan j s + 1 = 4^j * (3*s+1) := by
  induction j with
  | zero => simp [oddFan]
  | succ j ih => rw [oddFan,pow_succ',mul_assoc,←ih];ring

theorem odd_fan_run {s : ℕ} (ho : s%2=1) (j : ℕ) :
    oddFan j s % 2 = 1 ∧ F (2*j+1) (oddFan j s)=T s := by
  induction j with
  | zero => exact ⟨ho,rfl⟩
  | succ j ih =>
    have h : F 2 (4*oddFan j s + 1) = 3*oddFan j s + 1 := by
      generalize oddFan j s=b
      change T (T (4*b+1)) = _
      unfold T
      split_ifs <;> omega
    have he : F 2 (4*oddFan j s+1) = 2*T (oddFan j s) := by
      rw [h]
      have := ih.1
      generalize oddFan j s=b at this ⊢
      unfold T
      split <;> omega
    have ht : F 3 (4*oddFan j s+1) = T (oddFan j s) := by
      change T (F 2 _) = _
      rw [he]
      generalize T (oddFan j s)=z
      unfold T
      split <;> omega
    rw [oddFan]
    refine ⟨by omega,?_⟩
    rw [show 2*(j+1)+1=3+2*j by omega,addF,ht,←ih.2,
      show 2*j+1=1+2*j by omega,addF 1]
    rfl

theorem fan_halve (l b : ℕ) : F l (2^l*b) = b := by
  induction l with
  | zero => simp [F]
  | succ l ih =>
    have hh (z : ℕ) : F 1 (2*z) = z := by
      change T (2*z) = z
      unfold T
      split <;> omega
    rw [show l+1=1+l by omega,addF 1,pow_add,pow_one,mul_assoc,hh,ih]

theorem fan_lift_of (H : type_of% @fan_halve) {b l k u : ℕ} (hb : 0 < b)
    (hu : 2^(l+2)*b+1 = 3^(k+1)*u) :
    ∃ a, 0 < a ∧ a+1=2^k*u ∧ F (k+(l+2)) a = b := by
  rw [show l+2=2+l by omega,pow_add,pow_succ' 3,mul_assoc,mul_assoc 3] at hu
  norm_num only [Nat.reducePow] at hu
  have h₀ : 0 < u := by by_contra! hn;rw [show u=0 by omega,mul_zero] at hu;omega
  have hc : 1 < 2^k*u := by
    cases k with
    | zero =>
      simp only [pow_zero,one_mul] at hu ⊢
      have : 0 < 2^l*b := by positivity
      omega
    | succ k =>
      rw [pow_succ',mul_assoc]
      have : 0 < 2^k*u := by positivity
      omega
  let a := 2^k*u-1
  have ha : a+1=2^k*u := by unfold a;omega
  refine ⟨a,by omega,ha,?_⟩
  have hy := (Guard.climb ha).1
  have he : F 2 (F k a) = 2^l*b := by
    generalize F k a=z at hy ⊢
    change T (T z)=_
    unfold T
    split_ifs <;> omega
  rw [show l+2=2+l by omega,addF k,addF 2,he,H]

theorem fan_lift {b l k u : ℕ} (hb : 0 < b)
    (hu : 2^(l+2)*b+1 = 3^(k+1)*u) :
    ∃ a, 0 < a ∧ a+1=2^k*u ∧ F (k+(l+2)) a = b :=
  fan_lift_of fan_halve hb hu

theorem fan_at_of (O : type_of% @odd_fan_run) (H : type_of% @fan_lift) {x t j l k u : ℕ} (ho : F t x % 2 = 1)
    (hu : 2^(l+2)*oddFan j (F t x)+1 = 3^(k+1)*u) :
    ∃ a, 0 < a ∧ a+1=2^k*u ∧
      F (k+(l+2)+(2*j+1)) a = F (t+1) x := by
  obtain ⟨hp,he⟩ := O ho j
  obtain ⟨a,ha,hb,hc⟩ := H (by omega) hu
  exact ⟨a,ha,hb,by rw [addF _ (2*j+1),hc,he,addF t];rfl⟩

theorem fan_at {x t j l k u : ℕ} (ho : F t x % 2 = 1)
    (hu : 2^(l+2)*oddFan j (F t x)+1 = 3^(k+1)*u) :
    ∃ a, 0 < a ∧ a+1=2^k*u ∧
      F (k+(l+2)+(2*j+1)) a = F (t+1) x :=
  fan_at_of odd_fan_run fan_lift ho hu

theorem least_fan_at_of (A : type_of% @fan_at) {x t j l k : ℕ} (hx : LeastBad x) (ho : F t x % 2 = 1)
    (hd : 3^(k+1) ∣ 2^(l+2)*oddFan j (F t x)+1) :
    (x+1)*3^(k+1) ≤ 2^k*(2^(l+2)*oddFan j (F t x)+1) := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨a,_,ha,he⟩ := A ho hu
  have hb : Bad (F (k+(l+2)+(2*j+1)) a) := by rw [he];exact hx.1.along _
  have hl := hx.2 _ (Pay.bad_back (t:=k+(l+2)+(2*j+1)) hb)
  rw [hu,mul_left_comm (2^k),←ha,mul_comm (x+1)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem least_fan_at {x t j l k : ℕ} (hx : LeastBad x) (ho : F t x % 2 = 1)
    (hd : 3^(k+1) ∣ 2^(l+2)*oddFan j (F t x)+1) :
    (x+1)*3^(k+1) ≤ 2^k*(2^(l+2)*oddFan j (F t x)+1) :=
  least_fan_at_of fan_at hx ho hd

theorem fan_end_of (A : type_of% @fan_at) (H : type_of% @fan_halve) {x t s l k u : ℕ} (ho : s%2=1) (hy : F t x = 2^(l+4)*s)
    (hu : F t x + (2^(l+2)+1) = 3^(k+1)*u) :
    ∃ a, 0 < a ∧ a+1=2^k*u ∧ F (k+(l+5)) a = F (t+(l+5)) x := by
  have hs : F (t+(l+4)) x = s := by rw [addF,hy,H]
  have he : 2^(l+2)*oddFan 1 (F (t+(l+4)) x)+1 = 3^(k+1)*u := by
    rw [hs,oddFan,oddFan,←hu,hy,pow_add,pow_add]
    ring
  obtain ⟨a,ha,hb,hc⟩ := A (by rw [hs];exact ho) he
  exact ⟨a,ha,hb,hc⟩

theorem fan_end {x t s l k u : ℕ} (ho : s%2=1) (hy : F t x = 2^(l+4)*s)
    (hu : F t x + (2^(l+2)+1) = 3^(k+1)*u) :
    ∃ a, 0 < a ∧ a+1=2^k*u ∧ F (k+(l+5)) a = F (t+(l+5)) x :=
  fan_end_of fan_at fan_halve ho hy hu

end
end Coverage.Direct


