import Coverage.Blocks
namespace Coverage.Sep
open Nat Finset

def lc : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.lcm (k+1) (lc k)

theorem lc_spec (k : ℕ) : lcmUpto k = lc k := by
  induction k with
  | zero => simp [lcmUpto,lc]
  | succ k ih =>
    have he : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext i;simp;omega
    unfold lcmUpto at *
    rw [he,lcm_insert,ih,lc];rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
theorem base_table :
    ∀ k : Fin 260,
    (k.val ≤ 43 → lc (5*k.val+1) ≤ 432^k.val) ∧
    (43 ≤ k.val → lc ((5*k.val+6)/6) ≤ 432^(k.val-((5*k.val+6)/6))) := by
  decide +kernel

theorem base_stage (D : type_of% @denom) {b : ℕ} (hb : b < 260) :
    lcmUpto (5*b+1) ≤ 432^b := by
  obtain ⟨ha,hc⟩ := base_table ⟨b,hb⟩
  by_cases he : b ≤ 43
  · rw [lc_spec];exact ha he
  let m := (5*b+6)/6
  have h0 : 5*b+1 ≤ 6*m := by unfold m; omega
  have h1 : m ≤ b := by unfold m; omega
  have h2 : lcmUpto m ≤ 432^(b-m) := by rw [lc_spec];exact hc (by dsimp;omega)
  calc
    _ ≤ lcmUpto (6*m) := Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto h0)
    _ ≤ _ := D m
    _ ≤ 432^m * 432^(b-m) := Nat.mul_le_mul_left _ h2
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le h1]

theorem dense_of (D : type_of% @denom) :
    ∀ n : ℕ, ∃ j : ℕ, Odd j ∧ n ≤ j ∧ 19*j ≤ 20*n+19 ∧
      (43 ≤ n → 19*j+22 ≤ 20*n) ∧ lcmUpto (5*j+1) ≤ 432^j := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hb : n < 260
    · let j := 2*(n/2)+1
      have hu : j < 260 := by unfold j;omega
      exact ⟨j,⟨_,rfl⟩,by unfold j;omega,by unfold j;omega,by unfold j;omega,
        base_stage D hu⟩
    let m := (n+4)/6
    have hl : 43 ≤ m := by unfold m;omega
    have h0 : m < n := by unfold m;omega
    obtain ⟨j,_,hj,_,ha,hb'⟩ := ih m h0
    specialize ha hl
    exact ⟨6*j+1,⟨3*j,by omega⟩,by unfold m at *;omega,by unfold m at *;omega,
      by unfold m at *;omega,next_stage D hb'⟩

theorem dense (n : ℕ) :
    ∃ j : ℕ, Odd j ∧ n ≤ j ∧ 19*j ≤ 20*n+19 ∧
      (43 ≤ n → 19*j+22 ≤ 20*n) ∧ lcmUpto (5*j+1) ≤ 432^j :=
  dense_of denom n
end Coverage.Sep
