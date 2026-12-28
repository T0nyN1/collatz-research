import Coverage.TrioStackPair

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem stack_capacity {a b c k q e s : ℕ}
    (hh : 2^k*(a*4^q)<3^k*(b*3^q+c)) (hs : s≤q)
    (he : 3^e*(b*3^s+c)≤2^e*(a*4^s)) : e<k := by
  by_contra! hk
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  have hn : b*3^(s+n)+c≤(b*3^s+c)*4^n := by
    rw [pow_add,add_mul,←mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) n))
      (by simpa only [mul_one] using Nat.mul_le_mul_left c (show 1≤4^n from by
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)))
  have ht : 2^(k+r)*(a*4^s)*4^n<2^(k+r)*(a*4^s)*4^n := by
    calc
      _ = 2^r*(2^k*(a*4^(s+n))) := by rw [pow_add,pow_add];ring
      _ < 2^r*(3^k*(b*3^(s+n)+c)) := Nat.mul_lt_mul_of_pos_left hh (by positivity)
      _ ≤ 3^r*(3^k*((b*3^s+c)*4^n)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.mul_le_mul_left _ hn)
      _ = 3^(k+r)*(b*3^s+c)*4^n := by rw [pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_right _ he
  exact lt_irrefl _ ht

theorem RollTower.odd_capacity {x w k d q u : ℕ} (ht : RollTower x w k d)
    (hx : LeastBad x) (hw : w=2*4^q*u) (hu : u%2=1) :
    2^k*(8*4^q)<3^k*(3*3^q+0) := by
  have hl := hx.2 _ ((ht.high_odd hw hu).bad hx.1)
  apply Nat.lt_of_mul_lt_mul_left (a:=u)
  calc
    _ = 2^k*(4*w) := by rw [hw];ring
    _ < 2^k*(4*w+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 3^k*(2^k*d) := by rw [ht.top,mul_left_comm]
    _ ≤ 3^k*(3^(q+1)*u) := Nat.mul_le_mul_left _ (ht.price.trans hl)
    _ = _ := by rw [pow_succ'];ring

theorem RollTower.even_capacity {x m w k d q u : ℕ} (ht : RollTower x w k d)
    (h : RollBase x m) (hm : 2^k*d≤3*m+1)
    (hw : w=2*4^q*(2*u)) (hu : 0<u) :
    2^k*(16*4^q)<3^k*(9*3^q+1) := by
  have hr : RollHit (9*w+2) (9*(3^(q+1)*u)+2) := by
    rw [show w=4^(q+1)*u by rw [hw,pow_succ'];ring]
    exact ⟨2*(q+1),0,roll_scale_four _ _⟩
  have hl := h.least _ (ht.active.trans hr)
  have hb : 2^k*d≤3*(3^(q+1)*u)+u := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=u)
  calc
    _ = 2^k*(4*w) := by rw [hw];ring
    _ < 2^k*(4*w+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 3^k*(2^k*d) := by rw [ht.top,mul_left_comm]
    _ ≤ 3^k*(3*(3^(q+1)*u)+u) := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [pow_succ'];ring

end
end Coverage.GcdAttack.Trio

