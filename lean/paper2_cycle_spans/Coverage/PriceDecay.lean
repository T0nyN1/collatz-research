import Coverage.SqrtLife
namespace Coverage.Pay
open Finset
noncomputable section

def heat (w : Ticket) := fee w * Z (v w)/3

theorem heat_one (A : type_of% @sqrt_life) {w : Ticket} (hw : Sound w) :
    (heat (e w)+heat (f w))/2 ≤ rho*heat w := by
  unfold heat
  rw [(val_e w).1,(val_f hw).1]
  have hl : fee w * (Z (v w/2) + Z (grow (v w))) ≤ fee w * (2*rho*Z (v w)) := by
    by_cases hd : 0 < w.d
    · exact mul_le_mul_of_nonneg_left (A (hw.2.2 hd)) (fee_nn w)
    simp [fee,Nat.eq_zero_of_not_pos hd]
  have he := mul_le_mul_of_nonneg_right (fee_e w) (Z_nn (v w/2))
  have hf := mul_le_mul_of_nonneg_right (fee_f w) (Z_nn (grow (v w)))
  linarith only [hl,he,hf]

theorem price_decay (A : type_of% @sqrt_life) (n : ℕ) {w : Ticket} (hw : Sound w) :
    avg fee n w ≤ rho^n * heat w := by
  induction n generalizing w with
  | zero =>
    rw [avg,pow_zero,one_mul,heat]
    by_cases hd : 0 < w.d
    · linarith only [mul_le_mul_of_nonneg_left (Z_three (hw.2.2 hd)) (fee_nn w)]
    simp [fee,Nat.eq_zero_of_not_pos hd]
  | succ n ih =>
    rw [avg,pow_succ]
    linarith only [ih hw.e,ih hw.f,
      mul_le_mul_of_nonneg_left (heat_one A hw) (pow_nonneg rho_pos.le n)]

theorem price_range (A : type_of% @sqrt_life) (n l : ℕ) :
    ∑ i ∈ range l, avg fee (n+i) start ≤ 213*rho^n := by
  have h0 : heat start = 7 := by norm_num [heat,start,v,Z,z,fee]
  induction l generalizing n with
  | zero => rw [range_zero,sum_empty]; exact mul_nonneg (by norm_num) (pow_nonneg rho_pos.le _)
  | succ l ih =>
    rw [sum_range_succ',add_zero]
    have he : (∑ i ∈ range l, avg fee (n+(i+1)) start) =
        ∑ i ∈ range l, avg fee (n+1+i) start := by
      apply sum_congr rfl
      intro i _;rw [show n+(i+1)=n+1+i by omega]
    rw [he]
    have h1 := price_decay A n start_ok
    rw [h0] at h1
    have h2 := ih (n+1)
    rw [pow_succ,rho] at h2
    unfold rho at *
    linarith only [h1,h2,pow_nonneg (by norm_num : (0:ℝ) ≤ 967/1000) n]
end
end Coverage.Pay
