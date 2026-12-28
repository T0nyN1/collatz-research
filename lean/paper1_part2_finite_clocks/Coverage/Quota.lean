import Coverage.Row
namespace Coverage
open Collatz InverseBudget Finset

theorem even_odd (f : ℕ → ℕ) (m : ℕ) :
    ∑ a ∈ range (2*m), f a = (∑ b ∈ range m, f (2*b)) + ∑ b ∈ range m, f (2*b+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 2*m+2=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,
        sum_range_succ _ m,sum_range_succ _ m]
    omega

/-- On the odd branch, 3*b+2 permutes all the suffix words. -/
theorem odd_perm (f : ℕ → ℕ) (s : ℕ) (h : ∀ b, f b = f (b%2^s)) :
    (∑ b ∈ range (2^s), f (3*b+2)) = ∑ a ∈ range (2^s), f a := by
  let g := fun b : ℕ => (3*b+2)%2^s
  have hi : Set.InjOn g (range (2^s)) := by
    intro a ha b hb he
    have hh : 3*a+2 ≡ 3*b+2 [MOD 2^s] := he
    have hv : a % 2^s = b % 2^s := Nat.ModEq.cancel_left_of_coprime (c:=3)
      (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)) (Nat.ModEq.add_right_cancel' 2 hh)
    rwa [Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)] at hv
  have he : (range (2^s)).image g = range (2^s) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨b,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    · rw [card_image_of_injOn hi]
  calc
    _ = ∑ b ∈ range (2^s), f (g b) := sum_congr rfl (fun i _ => h _)
    _ = ∑ b ∈ (range (2^s)).image g, f b := (sum_image hi).symm
    _ = _ := by rw [he]

theorem T_odd (a : ℕ) : T (2*a+1) = 3*a+2 := by unfold T; split <;> omega

theorem low_E (s a : ℕ) : low (s+1) (2*a) = low s a := by
  have h : low s a ≤ 2^s := by simpa [odds] using low_le a (Nat.zero_le s)
  have ht : T (2*a) = a := by simp [T]
  rw [low,ht,show 2*a%2=0 by omega,pow_zero,one_mul,min_eq_right]
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem low_F (s a : ℕ) : low (s+1) (2*a+1) = min (2^(s+1)) (3*low s (3*a+2)) := by
  rw [low,T_odd,show (2*a+1)%2=1 by omega,pow_one]

/-- Scaled capped sum for all words, with the current cap/weight ratio 2^i/3^r. -/
def val (s i r : ℕ) : ℕ :=
  ∑ a ∈ range (2^s), min (2^i*2^s) (3^r * low s a)

theorem odd_sum (s : ℕ) : totalLow (s+1) = val s 1 1 := by
  unfold totalLow tags val
  rw [sum_filter,pow_succ',even_odd]
  have ho (b : ℕ) : (2*b+1)%2=1 := by omega
  have he (b : ℕ) : 2*b%2≠1 := by omega
  simp only [he,ho,ite_false,ite_true,sum_const_zero,zero_add,low_F,pow_succ']
  exact odd_perm (fun a => min (2*2^s) (3*low s a)) s
    (fun a => by rw [← low_mod])

theorem true_val (s : ℕ) : val s 0 0 = ∑ a ∈ range (2^s), low s a := by
  unfold val
  apply sum_congr rfl
  intro a _
  have h : low s a ≤ 2^s := by simpa [odds] using low_le a (Nat.zero_le s)
  simp [min_eq_right h]

theorem val_reset (s i r : ℕ) (h : 3^r ≤ 2^i) :
    val (s+1) i r = 3^r*(val s 0 0 + val s 1 1) := by
  have he : val (s+1) i r = 3^r * val (s+1) 0 0 := by
    rw [true_val,val,mul_sum]
    apply sum_congr rfl
    intro a _
    apply min_eq_right
    exact Nat.mul_le_mul h (by simpa [odds] using low_le a (Nat.zero_le (s+1)))
  rw [he,true_val,true_val,pow_succ',even_odd]
  simp only [low_E,low_F,pow_succ']
  have ho := odd_perm (fun a => min (2*2^s) (3*low s a)) s
    (fun a => by rw [← low_mod])
  rw [ho]
  simp [val]

theorem val_next (s i r : ℕ) (h : 2^i < 3^r) :
    val (s+1) i r = val s (i+1) r + val s (i+1) (r+1) := by
  unfold val
  rw [pow_succ',even_odd]
  have he : 2^i*(2*2^s) = 2^(i+1)*2^s := by rw [pow_succ];ring
  have ho (a : ℕ) : min (2^i*(2*2^s)) (3^r * low (s+1) (2*a+1)) =
      min (2^(i+1)*2^s) (3^(r+1) * low s (3*a+2)) := by
    rw [low_F,pow_succ',mul_min_of_nonneg _ _ (Nat.zero_le (3^r)),← min_assoc,
        min_eq_left (Nat.mul_le_mul_right _ h.le),he,pow_succ (3:ℕ) r,mul_assoc (3^r)]
  congr 1
  · exact sum_congr rfl (fun a _ => by rw [low_E,he])
  · simp only [ho]
    exact odd_perm (fun a => min (2^(i+1)*2^s) (3^(r+1)*low s a)) s
      (fun a => by rw [← low_mod])

def tab : ℕ → ℕ → ℕ → ℕ
  | 0,i,r => min (2^i) (3^r)
  | s+1,i,r =>
      if 3^r ≤ 2^i then 3^r*(tab s 0 0 + tab s 1 1)
      else tab s (i+1) r + tab s (i+1) (r+1)

theorem val_tab (s i r : ℕ) : val s i r = tab s i r := by
  induction s generalizing i r with
  | zero => simp [val,tab,low]
  | succ s ih =>
    rw [tab]
    split
    · rename_i h; rw [val_reset _ _ _ h,ih,ih]
    · rename_i h; rw [val_next _ _ _ (by omega),ih,ih]

theorem exact_tab (s : ℕ) : totalLow (s+1) = tab s 1 1 := (odd_sum s).trans (val_tab s _ _)

end Coverage
