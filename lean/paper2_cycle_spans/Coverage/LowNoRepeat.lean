import Coverage.LowNoLap
import Coverage.ArcStop
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

private theorem loop_bad_of_large {y d : ℕ} (hy : 2<y) (hd : 0<d) (he : F d y=y) : Bad y := by
  have h (k : ℕ) : F (k*d) y=y := by
    induction k with
    | zero => rw [Nat.zero_mul];rfl
    | succ k ih => rw [Nat.succ_mul,addF,ih,he]
  refine ⟨by omega,?_⟩
  intro r hr
  have hu : r≤r*d := by simpa using Nat.mul_le_mul_left r hd
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hu
  have hh := h r
  change F r y=1 at hr
  rw [hu,addF,hr] at hh
  have hl : F u 1=1 ∨ F u 1=2 := Coverage.one_small u
  omega

theorem low_no_repeat_of (N : type_of% @low_no_lap) {x z m i j : ℕ} (hz : 0<z)
    (hb : 1<x ∨ Bad z) (h : LowBand x z 0 m) (hi : i<j) (hj : j≤m) :
    arcOdd z i≠arcOdd z j := by
  classical
  intro he
  let y := arcOdd z i
  let d := arcTick z j-arcTick z i
  have lt := arc_mono hz hi
  have hd : 0<d := by unfold d;omega
  have ha : arcTick z i+d=arcTick z j := Nat.add_sub_of_le lt.le
  have hret : F d y=y := by
    change F d (F (arcTick z i) z)=_
    rw [← addF,ha]
    exact he.symm
  have hy : Bad y := by
    rcases hb with hx|hz'
    · have hlo := (h i (by omega)).1
      rw [Nat.zero_add] at hlo
      have ho := (arc_tick_spec hz i).2
      exact loop_bad_of_large (by unfold y;omega) hd hret
    exact hz'.along _
  have ex : ∃ p, 0<p ∧ F p y=y := ⟨d,hd,hret⟩
  let p := Nat.find ex
  have hp : 0<p ∧ F p y=y := Nat.find_spec ex
  have hm : p≤d := Nat.find_min' ex ⟨hd,hret⟩
  have hs : ∀ t, 0<t → t<p → F t y≠y :=
    fun t ht htp heq => Nat.find_min ex htp ⟨ht,heq⟩
  let q := odds p y
  have l : ArcLoop y p q := ⟨hy,hp.1,hp.2,rfl,arc_simple hp.2 hs⟩
  have hq : 0<q := by have := (arc_turn hy hp.1 hp.2 (show odds p y=q from rfl)).1;omega
  apply N (x:=x) l
  intro r hr
  rw [Nat.zero_add]
  have ht := ((arc_ticks l).before r).mpr (show r<q by omega)
  let u := arcTick z i+arcTick y r
  have hv : u≤arcTick z j := by unfold u;omega
  have hu : F u z=arcOdd y r := by unfold u;rw [addF];rfl
  have ho : F u z%2=1 := by rw [hu];exact (arc_tick_spec hy.1 r).2
  have hl : odds u z≤j := by
    have hc := arc_before (x:=z) hv
    rw [(arc_tick_spec hz j).1] at hc
    exact hc
  have ht' : arcTick z (odds u z)=u := arc_unique hz rfl ho
  have hr' := h (odds u z) (by omega)
  rw [Nat.zero_add,arcOdd,ht',hu] at hr'
  exact hr'

theorem low_no_repeat {x z m i j : ℕ} (hz : 0<z)
    (hb : 1<x ∨ Bad z) (h : LowBand x z 0 m) (hi : i<j) (hj : j≤m) :
    arcOdd z i≠arcOdd z j :=
  low_no_repeat_of low_no_lap hz hb h hi hj

end
end Coverage.Direct
