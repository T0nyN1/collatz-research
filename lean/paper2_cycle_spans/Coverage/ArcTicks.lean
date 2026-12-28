import Coverage.ArcTurn
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

structure ArcClock (x p q : ℕ) : Prop where
  atTick : ∀ i, odds (arcTick x i) x = i
  odd : ∀ i, arcOdd x i % 2 = 1
  pos : ∀ i, 0 < arcOdd x i
  update : ∀ i, 2^arcLen x i * arcOdd x (i+1) = 3*arcOdd x i+1
  jump : ∀ i, arcTick x (i+q)=p+arcTick x i
  period : Function.Periodic (arcOdd x) q
  before : ∀ i, arcTick x i < p ↔ i < q
  unique : ∀ i < q, ∀ j < q, arcOdd x i=arcOdd x j → i=j

theorem arc_ticks_of (T0 : type_of% @arc_time) {x p q : ℕ} (l : ArcLoop x p q) :
    ArcClock x p q := by
  have hx := l.bad.1
  have ht (i : ℕ) := T0 hx i
  have hj (i : ℕ) : arcTick x (i+q)=p+arcTick x i := by
    apply arc_unique hx
    · rw [odds_add,l.back,l.count,(ht i).1,add_comm]
    rw [addF,l.back]
    exact (ht i).2.1
  have hb (i : ℕ) : arcTick x i < p ↔ i<q := by
    constructor
    · intro hi
      have he := arc_before (x:=x) (show arcTick x i+1 ≤ p from hi)
      change odds (arcTick x i) x + arcOdd x i%2 ≤ odds p x at he
      rw [(ht i).1,(ht i).2.1,l.count] at he
      exact he
    intro hi
    by_contra! hn
    have he := arc_before (x:=x) hn
    rw [(ht i).1,l.count] at he
    omega
  refine ⟨fun i => (ht i).1,fun i => (ht i).2.1,fun i => posF hx _,
    fun i => (ht i).2.2.2,hj,?_,hb,?_⟩
  · intro i
    rw [arcOdd,arcOdd,hj,addF,l.back]
  intro i hi j hj' he
  have hv := l.simple (Finset.mem_range.mpr ((hb i).mpr hi))
    (Finset.mem_range.mpr ((hb j).mpr hj')) he
  exact (ht i).1.symm.trans ((congrArg (fun t => odds t x) hv).trans (ht j).1)

theorem arc_ticks {x p q : ℕ} (l : ArcLoop x p q) : ArcClock x p q :=
  arc_ticks_of arc_time l
end
end Coverage.Direct
