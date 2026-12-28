import Coverage.ArcTicks
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def crossZ (x i : ℕ) := 2^arcTick x i * arcOdd x i

theorem cross_odd_unique {a b u v : ℕ} (hu : u%2=1) (hv : v%2=1)
    (h : 2^a*u=2^b*v) : a=b ∧ u=v := by
  have aux {s t y z : ℕ} (hy : y%2=1) (he : 2^s*y=2^t*z) : t ≤ s := by
    by_contra! hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt hn
    rw [hk,add_assoc,pow_add,mul_assoc] at he
    have hh := Nat.mul_left_cancel (by positivity) he
    rw [pow_succ',mul_assoc] at hh
    omega
  have ha := le_antisymm (aux hv h.symm) (aux hu h)
  subst b
  exact ⟨rfl,Nat.mul_left_cancel (by positivity) h⟩

theorem cross_distinct {x p q i j : ℕ} (c : ArcClock x p q) (hq : 0 < q)
    (h : arcOdd x i=arcOdd x j) : i ≡ j [MOD q] :=
  c.unique _ (Nat.mod_lt i hq) _ (Nat.mod_lt j hq) (by rw [c.period.map_mod_nat,c.period.map_mod_nat,h])

structure CrossScaleData (x p q : ℕ) : Prop where
  clocks : ArcClock x p q
  step : ∀ i, crossZ x (i+1)=3*crossZ x i+2^arcTick x i
  lap : ∀ i n, crossZ x (i+n*q)=2^(n*p)*crossZ x i
  sep : ∀ i L A, 0 < L → L < q → 2^A*crossZ x i≠crossZ x (i+L)

theorem cross_scale_of (C : type_of% @arc_ticks) {x p q : ℕ}
    (l : ArcLoop x p q) : CrossScaleData x p q := by
  have c := C l
  refine ⟨c,?_,?_,?_⟩
  · intro i
    have hh : arcTick x i ≤ arcTick x (i+1) := by
      by_contra! hn
      have := arc_before (x:=x) hn.le
      rw [c.atTick,c.atTick] at this
      omega
    have he : arcTick x i+arcLen x i=arcTick x (i+1) := Nat.add_sub_of_le hh
    unfold crossZ
    rw [←he,pow_add,mul_assoc,c.update]
    ring
  · intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,←add_assoc,Nat.succ_mul,add_comm (n*p),pow_add,mul_assoc,←ih]
      unfold crossZ
      rw [c.jump,c.period _,pow_add,mul_assoc]
  intro i L A hL hq he
  unfold crossZ at he
  rw [←mul_assoc,←pow_add] at he
  have hy := (cross_odd_unique (c.odd i) (c.odd (i+L)) he).2
  have hd : i+L ≡ i+0 [MOD q] := cross_distinct c (by omega) hy.symm
  have hf : L%q=0%q := Nat.ModEq.add_left_cancel (Nat.ModEq.refl i) hd
  rw [Nat.mod_eq_of_lt hq,Nat.zero_mod] at hf
  omega

theorem cross_scale {x p q : ℕ} (l : ArcLoop x p q) : CrossScaleData x p q :=
  cross_scale_of arc_ticks l
end
end Coverage.Direct
