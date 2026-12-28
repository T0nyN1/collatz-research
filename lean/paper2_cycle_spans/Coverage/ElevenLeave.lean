import Coverage.ElevenVisit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

theorem eleven_leave_of (V : type_of% @eleven_visit) (C : type_of% @Pay.low_check)
    {x z h M : ℕ} (hx : LeastBad x) (hz : Bad z) (hu : x≤3^(2+13*h))
    (hm : ∀ k<h,3^(2+13*k)<x) (hlen : elevenLength h≤M) (N : ℕ) :
    (∃ i≤M, 9*x<2*arcOdd z (N+i)) ∨
    ∃ i, i+11≤M ∧ ∀ k<11, arcLen z (N+i+k)≤2 := by
  by_contra! he
  have hv : Bad (arcOdd z N) := hz.along _
  have hb (i) (hi : i≤M) : 2*arcOdd (arcOdd z N) i≤9*x := by
    rw [(ring_reclock hz.1 N i).1]
    exact he.1 i hi
  have hg (i) (hi : i+11≤M) : ∃ k<11, 2<arcLen (arcOdd z N) (i+k) := by
    obtain ⟨k,hk,ht⟩ := he.2 i hi
    exact ⟨k,hk,by rw [(ring_reclock hz.1 N (i+k)).2,←Nat.add_assoc];exact ht⟩
  obtain ⟨a,_,ha,_,_,j,_,hf⟩ := V (Pay.low_floor C hx.1) hv.1 hu hm hlen hb hg
  have ht : Bad (F j a) := by rw [hf];exact hv.along _
  exact ha.not_ge (hx.2 _ (Pay.bad_back (t:=j) ht))

theorem eleven_leave {x z h M : ℕ} (hx : LeastBad x) (hz : Bad z) (hu : x≤3^(2+13*h))
    (hm : ∀ k<h,3^(2+13*k)<x) (hlen : elevenLength h≤M) (N : ℕ) :
    (∃ i≤M, 9*x<2*arcOdd z (N+i)) ∨
    ∃ i, i+11≤M ∧ ∀ k<11, arcLen z (N+i+k)≤2 :=
  eleven_leave_of eleven_visit Pay.low_check hx hz hu hm hlen N

end
end Coverage.Direct
