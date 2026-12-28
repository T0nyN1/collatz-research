import InverseBudget

/-!
An inverse word is stored in forward order. Its head is the most recent
inverse letter. A chronological inverse prefix is therefore a list suffix.
The chronological inverse letters false and true mean E and F respectively.
-/

namespace Coverage
open Collatz InverseBudget
abbrev Word := List Bool

def odd : Word → ℕ
  | [] => 0
  | d :: w => odd w + if d then 1 else 0

def num : Word → ℕ
  | [] => 0
  | d :: w => 2 * num w + if d then 3 ^ odd w else 0

def G (r t : ℕ) : ℚ := 3 ^ r / 2 ^ t
def gain (w : Word) : ℚ := G (odd w) w.length
def offset (w : Word) : ℚ := (num w : ℚ) / 2 ^ w.length
def mass (w : Word) : ℚ := gain w ^ 2 / 3 ^ odd w
def Legal (w : Word) (y : ℕ) : Prop :=
  2 ^ w.length * y ≡ num w [MOD 3 ^ odd w]
instance (w : Word) (y : ℕ) : Decidable (Legal w y) := by
  unfold Legal Nat.ModEq
  infer_instance

@[simp] theorem odd_nil : odd [] = 0 := rfl
@[simp] theorem odd_E (w : Word) : odd (false::w) = odd w := by simp [odd]
@[simp] theorem odd_F (w : Word) : odd (true::w) = odd w + 1 := by simp [odd]
@[simp] theorem num_E (w : Word) : num (false::w) = 2 * num w := by simp [num]
@[simp] theorem num_F (w : Word) : num (true::w) = 2 * num w + 3 ^ odd w := by simp [num]
@[simp] theorem gain_nil : gain [] = 1 := by norm_num [gain,G]
@[simp] theorem offset_nil : offset [] = 0 := by norm_num [offset,num]
@[simp] theorem mass_nil : mass [] = 1 := by norm_num [mass]
theorem G_pos (r t : ℕ) : 0 < G r t := by unfold G; positivity
theorem gp (w : Word) : 0 < gain w := G_pos _ _
theorem op (w : Word) : 0 ≤ offset w := by unfold offset; positivity
theorem mp (w : Word) : 0 ≤ mass w := by unfold mass; positivity
theorem G_step (r t : ℕ) : G r (t+1) = G r t / 2 := by
  simp only [G,pow_succ]; ring
@[simp] theorem ge_step (w : Word) : gain (false::w) = gain w / 2 := by
  simp [gain,G_step]
@[simp] theorem gf_step (w : Word) : gain (true::w) = 3 * gain w / 2 := by
  simp [gain,G,pow_succ]; ring
@[simp] theorem be_step (w : Word) : offset (false::w) = offset w := by
  simp [offset,pow_succ]; ring
@[simp] theorem bf_step (w : Word) : offset (true::w) = offset w + gain w / 2 := by
  simp [offset,gain,G,pow_succ]; ring
@[simp] theorem me_step (w : Word) : mass (false::w) = mass w / 4 := by
  simp [mass]; ring
@[simp] theorem mf_step (w : Word) : mass (true::w) = 3 * mass w / 4 := by
  simp [mass,pow_succ]; ring

theorem num_inj {v w : Word} (ht : v.length = w.length) (ho : odd v = odd w) (hn : num v = num w) : v = w := by
  induction v generalizing w with
  | nil => simpa using ht.symm
  | cons a v ih =>
    cases w with
    | nil => simp at ht
    | cons b w =>
      have hl : v.length = w.length := by simpa using ht
      have nv : 3 ^ odd v % 2 = 1 := by simp [Nat.pow_mod]
      have nw : 3 ^ odd w % 2 = 1 := by simp [Nat.pow_mod]
      cases a <;> cases b <;> simp only [num_E,num_F] at hn
      · simp only [odd_E] at ho
        rw [ih hl ho (by omega)]
      · omega
      · omega
      · simp only [odd_F, Nat.add_right_cancel_iff] at ho
        rw [ho] at hn
        rw [ih hl ho (by omega)]

theorem odd_mono {v w : Word} (h : v <:+ w) : odd v ≤ odd w := by
  obtain ⟨u,rfl⟩ := h
  induction u with
  | nil => simp
  | cons b u ih => cases b <;> simp <;> omega

theorem offset_mono {v w : Word} (h : v <:+ w) : offset v ≤ offset w := by
  obtain ⟨u,rfl⟩ := h
  induction u with
  | nil => simp
  | cons b u ih =>
    cases b <;> simp only [List.cons_append,be_step,bf_step]
    · exact ih
    · exact ih.trans (le_add_of_nonneg_right (half_pos (gp _)).le)

theorem legal_tail {d : Bool} {w : Word} {y : ℕ} (h : Legal (d::w) y) : Legal w y := by
  unfold Legal at *
  have hd : 3^odd w ∣ 3^odd (d::w) :=
    pow_dvd_pow _ (odd_mono (List.suffix_cons _ _))
  have H := h.of_dvd hd
  rw [List.length_cons,pow_succ',mul_assoc] at H
  apply Nat.ModEq.cancel_left_of_coprime (c := 2) (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 3 2))
  cases d
  · simpa using H
  · rw [num_F,add_comm] at H
    exact H.trans (by simp [Nat.ModEq])

theorem legal_mono {v w : Word} {y : ℕ} (h : v <:+ w) (hy : Legal w y) : Legal v y := by
  obtain ⟨u,rfl⟩ := h
  induction u with
  | nil => exact hy
  | cons b u ih => exact ih (legal_tail hy)

theorem legal_congr {w : Word} {y z : ℕ} (hy : Legal w y)
    (hz : y ≡ z [MOD 3^odd w]) : Legal w z :=
  (hz.symm.mul_left _).trans hy

theorem unique_class {w : Word} {y z : ℕ} (hy : Legal w y) (hz : Legal w z) :
    y ≡ z [MOD 3^odd w] := by
  apply Nat.ModEq.cancel_left_of_coprime (c := 2^w.length)
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2))
  exact Nat.ModEq.trans hy (Nat.ModEq.symm hz)

end Coverage
