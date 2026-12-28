import Coverage.Price
namespace Coverage.Pay
open Nat Finset

/-- The index only chooses a tangent. Its accuracy is not a hypothesis. -/
def mark (w : Ticket) := Nat.log2 ((2*w.a-3*w.c)/(6*w.c))
def rawLife (w : Ticket) :=
  5*mark w*256 + up (7*256*(2*w.a-3*w.c)) (9*w.c*2^mark w)

def totalPrice : ℕ → Ticket → ℕ
  | 0,w => w.d*rawLife w
  | n+1,w => if w.d = 0 then 0 else totalPrice n (e w) + totalPrice n (f w)

set_option maxHeartbeats 8000000 in
theorem initial_price : totalPrice 16 start = 14196183627 := by decide +kernel

theorem life_bound {w : Ticket} (hw : Sound w) (hd : 0 < w.d) :
    256*life (v w) ≤ rawLife w := by
  have hc := hw.2.1
  have hc' : (0:ℝ) < w.c := by exact_mod_cast hc
  have hv := hw.2.2 hd
  have ha : 3*w.c ≤ 2*w.a := by
    unfold v at hv
    rw [le_div_iff₀ hc'] at hv
    have : 6*w.c ≤ w.a := by exact_mod_cast hv
    omega
  let i := mark w
  have hu := up_ge (7*256*(2*w.a-3*w.c)) (by positivity : 0 < 9*w.c*2^i)
  have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
  push_cast [Nat.cast_sub ha] at hu'
  let z := up (7*256*(2*w.a-3*w.c)) (9*w.c*2^i)
  have ht : 256*(7*lamp (v w)/2^i) ≤ z := by
    unfold lamp v
    field_simp
    unfold z
    linarith only [hu']
  apply le_trans (mul_le_mul_of_nonneg_left (life_upper hv i) (by norm_num))
  change _ ≤ ((5*i*256+z:ℕ):ℝ)
  push_cast
  linarith only [ht]

theorem total_zero {w : Ticket} (hd : w.d=0) (n : ℕ) : totalPrice n w = 0 := by
  cases n <;> simp [totalPrice,hd]

theorem total_bound (n : ℕ) {w : Ticket} (hw : Sound w) :
    65536 * 2^n * avg pot n w ≤ totalPrice n w := by
  induction n generalizing w with
  | zero =>
    rw [avg,totalPrice,pot,fee]
    by_cases hd : 0 < w.d
    · have h := mul_le_mul_of_nonneg_left (life_bound hw hd) (Nat.cast_nonneg (α:=ℝ) w.d)
      push_cast;linarith only [h]
    simp [Nat.eq_zero_of_not_pos hd]
  | succ n ih =>
    have he : totalPrice (n+1) w = totalPrice n (e w) + totalPrice n (f w) := by
      rw [totalPrice]
      split
      · rename_i h
        rw [total_zero (by simp [e,take,h]),total_zero (by simp [f,take,h]),zero_add]
      rfl
    rw [he,Nat.cast_add,pow_succ,avg]
    linarith only [ih hw.e,ih hw.f]

theorem price16_of (P : type_of% @price) :
    ∀ l : ℕ, (∑ i ∈ range l, avg fee (16+i) start) ≤ 14196183627/4294967296 := by
  intro l
  have h := total_bound 16 start_ok
  rw [initial_price] at h
  norm_num at h
  linarith only [h,P start_ok 16 l,avg_nn pot_nn (16+l) start]

theorem price16 (l : ℕ) :
    (∑ i ∈ range l, avg fee (16+i) start) ≤ 14196183627/4294967296 :=
  price16_of price l

end Coverage.Pay
