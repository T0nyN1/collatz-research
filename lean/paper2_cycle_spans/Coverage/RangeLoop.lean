import Coverage.RangeReturn
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem range_loop_of (B : type_of% @range_return) (S : type_of% @range_stop)
    {x z L i j : ℕ} (hx : 1<x) (hz : 0<z) (ho : z%2=1) (hl : i<j) (hu : j≤L)
    (hb : ∀ k≤L, x≤arcOdd z k ∧ arcOdd z k<3*x)
    (hs : ∀ k<L, arcLen z k≤2) (he : arcOdd z i=arcOdd z j) : False := by
  classical
  obtain ⟨q,hq,hq',hret⟩ := B hz ho hl hu hs he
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
  have hb' : RangeBound x z := by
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
  exact S (q:=odds (Nat.find ex) z) ⟨hbad,ha,hc,rfl,arc_simple hc hm⟩ hb' hs'

theorem range_loop
    {x z L i j : ℕ} (hx : 1<x) (hz : 0<z) (ho : z%2=1) (hl : i<j) (hu : j≤L)
    (hb : ∀ k≤L, x≤arcOdd z k ∧ arcOdd z k<3*x)
    (hs : ∀ k<L, arcLen z k≤2) (he : arcOdd z i=arcOdd z j) : False :=
  range_loop_of range_return range_stop hx hz ho hl hu hb hs he
end
end Coverage.Direct
