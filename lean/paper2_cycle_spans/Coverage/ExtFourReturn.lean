import Coverage.ExtFourCount
namespace Coverage.RayAttack.Large
open Coverage.Direct
noncomputable section

theorem trio_subhalf_of (A : type_of% @Wide.total_cost) (B : type_of% @Wide.delay_return) {x N : ℕ} {y : ℕ → ℕ} (hn : 140^20*x^9≤N^20)
    (ho : ∀ i≤N, y i%2=1) (hb : ∀ i≤N, x≤y i ∧ y i<4*x)
    (he : ∀ i<N, ShortOdd (y i) (y (i+1))) :
    ∃ q, 0<q ∧ q≤N ∧ y 0=y q := by
  have H : Wide.Segment x N y := ⟨ho,hb,he⟩
  have hp : 0<x := by have := hb 0 (by omega);omega
  obtain ⟨k,ha,hb⟩ := Wide.cover (x-1)
  rw [Nat.sub_add_cancel hp] at ha hb
  have ht : k+(k+1)*Wide.states k≤N := by
    apply (Nat.pow_le_pow_iff_left (by decide : 20≠0)).mp
    calc
      _ ≤ 85^20*(3^k)^9 := A k
      _ ≤ 85^20*(3*x)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 9)
      _ = (85^20*3^9)*x^9 := by rw [mul_pow,mul_assoc]
      _ ≤ 140^20*x^9 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := hn
  obtain ⟨q,hq,ht',hu⟩ := B H ha ht
  exact ⟨q,hq,by omega,hu⟩

theorem trio_subhalf {x N : ℕ} {y : ℕ → ℕ} (hn : 140^20*x^9≤N^20)
    (ho : ∀ i≤N, y i%2=1) (hb : ∀ i≤N, x≤y i ∧ y i<4*x)
    (he : ∀ i<N, ShortOdd (y i) (y (i+1))) :
    ∃ q, 0<q ∧ q≤N ∧ y 0=y q :=
  trio_subhalf_of Wide.total_cost Wide.delay_return hn ho hb he
end
end Coverage.RayAttack.Large

