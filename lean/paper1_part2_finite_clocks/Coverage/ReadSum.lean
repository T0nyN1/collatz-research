import Coverage.Charge
import Coverage.Quota
namespace Coverage.Pay
open Collatz Finset
noncomputable section

theorem read_same {s x y : ℕ} (h : bits s x = bits s y) (w : Ticket) :
    read s w x = read s w y := by
  induction s generalizing w x y with
  | zero => rfl
  | succ s ih =>
    rw [bits,bits,List.cons.injEq] at h
    have h1 : x%2=1 ↔ y%2=1 := by simpa using h.1
    have he : advance w x=advance w y := by
      unfold advance;split_ifs <;>first | rfl | omega
    rw [read,read,he]
    exact ih h.2 _

theorem read_mod (s x : ℕ) (w : Ticket) : read s w x = read s w (x%2^s) := by
  apply read_same
  have h := (shift s (x%2^s) (x/2^s)).1
  rw [Nat.mod_add_div] at h
  exact h

theorem real_split (F : ℕ → ℝ) (m : ℕ) :
    ∑ a ∈ range (2*m), F a = (∑ b ∈ range m, F (2*b)) + ∑ b ∈ range m, F (2*b+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 2*m+2=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,
        sum_range_succ _ m,sum_range_succ _ m]
    ring

theorem read_mean (s : ℕ) (w : Ticket) :
    ∑ a ∈ range (2^s), fee (read s w a) = 2^s * avg fee s w := by
  induction s generalizing w with
  | zero => simp [read,avg]
  | succ s ih =>
    have he (a : ℕ) : read (s+1) w (2*a) = read s (e w) a := by
      simp [read,advance,T]
    have ho (a : ℕ) : read (s+1) w (2*a+1) = read s (f w) (3*a+2) := by
      simp [read,advance,T_odd]
    have hp := odd_perm (fun i => (read s (f w) i).d) s
      (fun b => congrArg Ticket.d (read_mod s b (f w)))
    have hp' : (∑ b ∈ range (2^s), fee (read s (f w) (3*b+2))) =
        ∑ a ∈ range (2^s), fee (read s (f w) a) := by
      unfold fee
      rw [←sum_div,←sum_div]
      congr 1
      exact_mod_cast hp
    rw [pow_succ' (2:ℕ),real_split]
    simp only [he,ho]
    rw [hp',ih,ih,avg,pow_succ];ring

end
end Coverage.Pay
