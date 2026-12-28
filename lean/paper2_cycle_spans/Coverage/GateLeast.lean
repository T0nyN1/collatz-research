import Coverage.GateFull
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem gate_least_of (D : type_of% @gate_full) {x z u m : ℕ} (hx : LeastBad x) (hz : Bad z)
    (h : z+5=8^(m+1)*u) (hc : u%8=5) :
    8*x+25≤3*z := by
  by_contra! he
  obtain ⟨a,i,j,_,ha,_,hm,_⟩ := D he h hc
  have hb : Bad (F j a) := by rw [←hm];exact hz.along i
  exact ha.not_ge (hx.2 a (Pay.bad_back (t:=j) hb))

theorem gate_least {x z u m : ℕ} (hx : LeastBad x) (hz : Bad z)
    (h : z+5=8^(m+1)*u) (hc : u%8=5) :
    8*x+25≤3*z :=
  gate_least_of gate_full hx hz h hc

theorem gate_first_bad {x u m : ℕ} (hx : LeastBad x)
    (h : x+5=8^(m+1)*u) : u%8≠5 := by
  intro hc
  have := gate_least hx hx.1 h hc
  omega
end
end Coverage.Direct
