import Coverage.Charge
import Coverage.ReadSum
-- T307 (public copy): imports added (no longer provided through a pruned import chain)
namespace Coverage.Pay
open Collatz

theorem Sound.next {w : Ticket} (hw : Sound w) (x : ℕ) : Sound (advance w x) := by
  unfold advance;split
  · exact hw.e
  exact hw.f

theorem keep {w : Ticket} {x : ℕ} {r : ℝ} (hw : Sound w) (hf : r ≤ fee w)
    (h : 6 ≤ v (advance w x) - g (advance w x)*r) :
    r ≤ fee (advance w x) := by
  by_cases hx : x%2=0
  · simp only [advance,ite_eq_left hx,e] at h ⊢
    exact fee_of_take (r:=r) hw.1 (Nat.mul_pos (by decide) hw.2.1) hf h
  · simp only [advance,ite_eq_right hx,f] at h ⊢
    exact fee_of_take (r:=r) (Nat.mul_pos (by decide) hw.1)
      (Nat.mul_pos (by decide) hw.2.1) hf h

theorem forward {w : Ticket} {x : ℕ} {r H : ℝ} (hw : Sound w) (hx : M ≤ x)
    (hh : 0 ≤ H) (h : x*H ≤ v w - g w*r + x*rate x) :
    (T x:ℝ)*H ≤ v (advance w x) - g (advance w x)*r := by
  rw [scaled_rate (pos_M.trans_le hx)] at h
  unfold advance
  split
  · rename_i he
    rw [ite_eq_left he] at h
    have ht : (2:ℝ)*T x = x := by
      exact_mod_cast (show 2*T x = x by unfold T;split_ifs;omega)
    rw [(val_e w).1,(val_e w).2]
    linarith only [congrArg (fun u : ℝ => u*H) ht,h]
  · rename_i ho
    rw [ite_eq_right ho] at h
    have ht : (2048:ℝ)*T x ≤ 3073*x := by
      have hl := m_big.trans hx
      exact_mod_cast (show 2048*T x ≤ 3073*x by unfold T;split_ifs;omega)
    rw [(val_f hw).1,(val_f hw).2,grow]
    linarith only [mul_le_mul_of_nonneg_right ht hh,h]

theorem travel {w : Ticket} {r : ℝ} {s t x : ℕ} (hw : Sound w)
    (hh : High t x) (hs : s < t) (hf : r ≤ fee w)
    (h : x*(capital t x - due t x) ≤ v w - g w*r) :
    r ≤ fee (read s w x) := by
  induction s generalizing w x t with
  | zero => exact hf
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      have hx : M ≤ x := hh 0 (by omega)
      have hh' : High t (T x) := fun i hi => hh (i+1) (by omega)
      have ht : 0 < t := by omega
      have ht' : 0 < T x := pos_M.trans_le (hh' 0 ht)
      have h' : (T x:ℝ)*capital t (T x) ≤ v (advance w x) - g (advance w x)*r := by
        apply forward hw hx (cap_nn _ _)
        rw [due,Nat.add_sub_cancel] at h
        linarith only [h]
      have h6 := (floor_cap ht ht').trans h'
      rw [read]
      apply ih (hw.next _) hh' (by omega) (keep hw hf h6)
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (charge_nn ht (T x)))
        (Nat.cast_nonneg _)).trans h'

theorem transfer {s t x : ℕ} (hh : High t x) (hs : s < t) :
    (x:ℝ)*due t x ≤ fee (read s start x) := by
  by_cases h : 0 < due t x
  · have hx : 0 < x := pos_M.trans_le (hh 0 (by omega))
    apply travel start_ok hh hs
    · have ht := (le_div_iff₀' (by positivity : (0:ℝ)<x)).mp
        (due_bound (by omega : 0<t) hx)
      rw [show fee start=7 by norm_num [fee,start]];exact ht
    rw [active (by omega) h]
    norm_num [v,g,start]
    rw [mul_sub,show (x:ℝ)*(6/x) = 6 by field_simp]
  exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt h)).trans (fee_nn _)

end Coverage.Pay
