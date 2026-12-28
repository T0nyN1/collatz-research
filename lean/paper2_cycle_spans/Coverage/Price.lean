import Coverage.Ticket
namespace Coverage.Pay
open Finset
noncomputable section

def avg (F : Ticket → ℝ) : ℕ → Ticket → ℝ
  | 0,w => F w
  | n+1,w => (avg F n (e w) + avg F n (f w))/2

theorem avg_nn {F : Ticket → ℝ} (h : ∀ x, 0 ≤ F x) (n : ℕ) (w : Ticket) : 0 ≤ avg F n w := by
  induction n generalizing w with
  | zero => exact h w
  | succ n ih => rw [avg];exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem one_price (L : type_of% @life_step) {w : Ticket} (hw : Sound w) :
    fee w + (pot (e w)+pot (f w))/2 ≤ pot w := by
  unfold pot
  rw [(val_e w).1,(val_f hw).1]
  have hl : fee w * (2 + life (v w/2) + life (grow (v w))) ≤ fee w * (2*life (v w)) := by
    by_cases hd : 0 < w.d
    · exact mul_le_mul_of_nonneg_left (L (hw.2.2 hd)) (fee_nn w)
    simp [fee,Nat.eq_zero_of_not_pos hd]
  have he := mul_le_mul_of_nonneg_right (fee_e w) (life_nn (v w/2))
  have hf := mul_le_mul_of_nonneg_right (fee_f w) (life_nn (grow (v w)))
  linarith only [hl,he,hf]

theorem level_price (L : type_of% @life_step) (n : ℕ) {w : Ticket} (hw : Sound w) :
    avg fee n w + avg pot (n+1) w ≤ avg pot n w := by
  induction n generalizing w with
  | zero => exact one_price L hw
  | succ n ih =>
    change (avg fee n (e w)+avg fee n (f w))/2 +
      (avg pot (n+1) (e w)+avg pot (n+1) (f w))/2 ≤
      (avg pot n (e w)+avg pot n (f w))/2
    linarith only [ih hw.e,ih hw.f]

theorem price_of (L : type_of% @life_step) :
    ∀ {w : Ticket}, Sound w → ∀ n l : ℕ,
    (∑ i ∈ range l, avg fee (n+i) w) + avg pot (n+l) w ≤ avg pot n w := by
  intro w hw n l
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,←Nat.add_assoc]
    linarith only [ih,level_price L (n+l) hw]

theorem price {w : Ticket} (hw : Sound w) (n l : ℕ) :
    (∑ i ∈ range l, avg fee (n+i) w) + avg pot (n+l) w ≤ avg pot n w :=
  price_of life_step hw n l

end
end Coverage.Pay
