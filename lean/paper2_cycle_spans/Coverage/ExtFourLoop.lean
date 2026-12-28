import Coverage.ExtFourReturn
import Coverage.ExtFourFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.RayAttack.Large

theorem ext_four_loop_of (U : type_of% @trio_subhalf) {x z L : ℕ} {P : ℕ → Prop} (hx : 1<x) (hn : 140^20*x^9≤L^20)
    (hz : 0<z) (ho : z%2=1)
    (hb : ∀ i≤L, x≤arcOdd z i ∧ arcOdd z i<4*x ∧ P (arcOdd z i))
    (hs : ∀ k<L, arcLen z k≤2) :
    ∃ p q, ArcLoop z p q ∧ q≤L ∧
      (∀ k, x≤arcOdd z k ∧ arcOdd z k<4*x ∧ P (arcOdd z k)) ∧ (∀ k, arcLen z k≤2) := by
  classical
  obtain ⟨q,hq,hq',hu⟩ := U hn (y:=arcOdd z) (fun k _ => (arc_tick_spec hz k).2)
    (fun i hi => ⟨(hb i hi).1,(hb i hi).2.1⟩)
    (fun i hi => range_short hz i (hs i hi))
  have hret : arcOdd z q=z := by rw [←hu,arcOdd,range_zero hz ho];rfl
  have hh : F (arcTick z q) z=z := hret
  have ht (k : ℕ) : arcTick z (k+q)=arcTick z q+arcTick z k := by
    apply arc_unique hz
    · rw [odds_add,hh,(arc_tick_spec hz q).1,(arc_tick_spec hz k).1,add_comm]
    rw [addF,hh]
    exact (arc_tick_spec hz k).2
  have hp : Function.Periodic (arcOdd z) q := by
    intro k;rw [arcOdd,arcOdd,ht,addF,hh]
  have hp' : Function.Periodic (arcLen z) q := by
    intro k
    rw [arcLen,arcLen,show k+q+1=k+1+q by omega,ht,ht]
    omega
  have hb' : ∀ k, x≤arcOdd z k ∧ arcOdd z k<4*x ∧ P (arcOdd z k) := by
    intro k
    rw [←hp.map_mod_nat k]
    exact hb _ ((Nat.mod_lt k hq).le.trans hq')
  have hs' (k : ℕ) : arcLen z k≤2 := by
    rw [←hp'.map_mod_nat k]
    exact hs _ ((Nat.mod_lt k hq).trans_le hq')
  have hbad : Bad z := by
    refine ⟨hz,?_⟩
    intro k hk
    change F k z=1 at hk
    have hm := (hb' (odds k z)).1
    rw [arcOdd,arc_unique hz rfl (show F k z%2=1 by rw [hk]),hk] at hm
    omega
  have ex : ∃ p, 0<p ∧ F p z=z :=
    ⟨arcTick z q,by have := arc_mono hz hq;omega,hh⟩
  obtain ⟨ha,hc⟩ := Nat.find_spec ex
  have hm : ∀ k, 0<k → k<Nat.find ex → F k z≠z :=
    fun k hk hf hr => Nat.find_min ex hf ⟨hk,hr⟩
  have hnum : odds (Nat.find ex) z ≤ q := by
    have hp : Nat.find ex ≤ arcTick z q := Nat.find_min' ex ⟨by have := arc_mono hz hq;omega,hh⟩
    obtain ⟨u,hu'⟩ := Nat.exists_eq_add_of_le hp
    have hf := (arc_tick_spec hz q).1
    rw [hu',odds_add] at hf
    omega
  exact ⟨_,_,⟨hbad,ha,hc,rfl,arc_simple hc hm⟩,hnum.trans hq',hb',hs'⟩

theorem ext_four_loop {x z L : ℕ} {P : ℕ → Prop} (hx : 1<x) (hn : 140^20*x^9≤L^20)
    (hz : 0<z) (ho : z%2=1)
    (hb : ∀ i≤L, x≤arcOdd z i ∧ arcOdd z i<4*x ∧ P (arcOdd z i))
    (hs : ∀ k<L, arcLen z k≤2) :
    ∃ p q, ArcLoop z p q ∧ q≤L ∧
      (∀ k, x≤arcOdd z k ∧ arcOdd z k<4*x ∧ P (arcOdd z k)) ∧ (∀ k, arcLen z k≤2) :=
  ext_four_loop_of trio_subhalf hx hn hz ho hb hs
end
end Coverage.Direct
