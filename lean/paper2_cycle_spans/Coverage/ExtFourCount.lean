import Coverage.ExtFourScale

namespace Coverage.RayAttack.Large.Wide
open Coverage.Direct
set_option autoImplicit false
noncomputable section


theorem delay (k : ℕ) : 8^k*k≤13^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k<2
    · interval_cases k <;> decide
    rw [pow_succ 8,pow_succ 13]
    calc
      _ = 8^k*(8*(k+1)) := by rw [mul_assoc]
      _ ≤ 8^k*(13*k) := Nat.mul_le_mul_left _ (by omega)
      _ = 8^k*k*13 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- The maximum of the normalized clock budget occurs at k=111. -/
theorem delay_peak (m : ℕ) : (2*m+3)^20*(13^20)^m ≤ 85^20*(8^20*3^9)^m := by
  have small : ∀ r : Fin 112,
      (2*r.val+3)^20*(13^20)^r.val ≤ 85^20*(8^20*3^9)^r.val := by decide +kernel
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases h : m+1<112
    · exact small ⟨m+1,h⟩
    have ht : 13^20*(2*(m+1)+3)^20 ≤ (8^20*3^9)*(2*m+3)^20 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<225^20)
      calc
        _ = 13^20*(225*(2*(m+1)+3))^20 := by rw [mul_pow];ring
        _ ≤ 13^20*(227*(2*m+3))^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (13^20*227^20)*(2*m+3)^20 := by rw [mul_pow,mul_assoc]
        _ ≤ (8^20*3^9*225^20)*(2*m+3)^20 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    calc
      _ = (13^20*(2*(m+1)+3)^20)*(13^20)^m := by rw [pow_succ (13^20)];ring
      _ ≤ (8^20*3^9*(2*m+3)^20)*(13^20)^m := Nat.mul_le_mul_right _ ht
      _ = (8^20*3^9)*((2*m+3)^20*(13^20)^m) := by rw [mul_assoc]
      _ ≤ (8^20*3^9)*(85^20*(8^20*3^9)^m) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ' (8^20*3^9) m];ring

def states (k : ℕ) : ℕ := (2*13^k)/8^k

theorem total_cost (k : ℕ) : (k+(k+1)*states k)^20 ≤ 85^20*(3^k)^9 := by
  have hK : 8^k*states k≤2*13^k := Nat.mul_div_le _ _
  have hc : 8^k*(k+(k+1)*states k)≤(2*k+3)*13^k := by
    calc
      _ = 8^k*k+(k+1)*(8^k*states k) := by ring
      _ ≤ 13^k+(k+1)*(2*13^k) := Nat.add_le_add (delay k) (Nat.mul_le_mul_left _ hK)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(8^k)^20)
  calc
    _ = (8^k*(k+(k+1)*states k))^20 := (mul_pow _ _ _).symm
    _ ≤ ((2*k+3)*13^k)^20 := Nat.pow_le_pow_left hc _
    _ = (2*k+3)^20*(13^20)^k := by rw [mul_pow,←pow_mul 13,Nat.mul_comm k 20,pow_mul 13]
    _ ≤ 85^20*(8^20*3^9)^k := delay_peak k
    _ = _ := by
      rw [mul_pow (8^20) (3^9),←pow_mul 8,←pow_mul 3,Nat.mul_comm 20 k,Nat.mul_comm 9 k,
        pow_mul 8,pow_mul 3]
      ring

theorem delay_return {x k N : ℕ} {y : ℕ → ℕ} (H : Segment x N y)
    (hh : x≤3^k) (ht : k+(k+1)*states k≤N) :
    ∃ q, 0<q ∧ q≤(k+1)*states k ∧ y 0=y q := by
  have hc (i : ℕ) (_hi : i+k≤N) : (counts x y i k).2≤states k := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<8^k)).mpr
    rw [Nat.mul_comm]
    exact (growth x y i k).1
  obtain ⟨i,j,hi,hj,hu⟩ := collision_of H ht hh hc
  exact ⟨j-i,by omega,by omega,start H hi (by omega) hu⟩

end
end Coverage.RayAttack.Large.Wide

