import Coverage.ClockEarliest
import Coverage.ClockTax
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem clock_together_of (W : type_of% @Pay.clock_window) (E : type_of% @clock_earliest) :
    ∀ {k a b m i j : ℕ}, k≤2^m → 0<a → 0<b →
      Pay.HighAt (21*clockScale m) k a → Pay.HighAt (21*clockScale m) k b →
      Pay.Near (clockScale m) a b → Pay.Near (clockScale m) b a →
      i ≤ k → j≤k → orbit T i a=orbit T j b → odds k a=odds k b := by
  intro k a b m i j hk ha hb hh hg hx hy hi hj he
  obtain ⟨u,hu,eu,su⟩ := E i a
  obtain ⟨v,hv,ev,sv⟩ := E j b
  have ht := eu.trans (he.trans ev.symm)
  have h1 : Pay.HighAt (21*clockScale m) u a :=
    fun z hz => hh z (by omega)
  have h2 : Pay.HighAt (21*clockScale m) v b :=
    fun z hz => hg z (by omega)
  obtain ⟨huv,hw⟩ := W (d:=m) ha hb h1 h2 su sv ht hx hy
    (Or.inr (by unfold Pay.width;omega))
  subst v
  have hf (x : ℕ) : odds k x=odds u x+odds (k-u) (orbit T u x) := by
    rw [←Coverage.odds_join,Nat.add_sub_of_le (hu.trans hi)]
  rw [hf a,hf b,ht,hw]

theorem clock_together (hk : k≤2^m) (ha : 0<a) (hb : 0<b)
    (hh : Pay.HighAt (21*clockScale m) k a) (hg : Pay.HighAt (21*clockScale m) k b)
    (hx : Pay.Near (clockScale m) a b) (hy : Pay.Near (clockScale m) b a)
    (hi : i ≤ k) (hj : j≤k) (he : orbit T i a=orbit T j b) :
    odds k a=odds k b :=
  clock_together_of Pay.clock_window clock_earliest hk ha hb hh hg hx hy hi hj he

end
end Coverage.Shade
