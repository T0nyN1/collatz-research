import Coverage.YardDirect
import Coverage.ShadowRows
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

open Coverage.RayAttack.Runaway

def YardPermit (x D u h : ℕ) : Prop :=
  ∃ n d e b g c q w r, D=7*(n+1)+d ∧ ShadowLoop g ∧ ShadowLeg d e b g c ∧
    ShadowGate (2*h+1) (h+1) 1 g c q w ∧ 0<r ∧
    3^r ∣ 2^(22*n+e)*u-(b-1) ∧ 2^r*(2^(22*n+e)*u-(b-1))≤3^r*x

theorem yard_visit_of (P : type_of% @shadow_pay) (G : type_of% @yard_fork)
    {x m D u h k : ℕ} (hx : 3*m≤x) (H : SevenData m D u h k)
    (C : YardPermit x D u h) : AltVia x (9*m+2) := by
  obtain ⟨n,d,e,b,g,c,q,w,r,rfl,l,b₀,s,hr,hv,hf⟩ := C
  have hk : 9^(7*(n+1)+d)*u=2^(2*h+1)*k+1 := by
    rw [pow_succ',pow_mul 2 2]
    exact H.land
  obtain ⟨a,ha,hl,he,_⟩ := P l b₀ s H.pos hk hr hv hf
  by_contra hn
  have h₁ := (G (yard_of_not hx hn) H).2
  exact hn ⟨a,ha,hl,h₁.trans ⟨0,_,he.symm⟩⟩

theorem yard_visit {x m D u h k : ℕ} (hx : 3*m≤x) (H : SevenData m D u h k)
    (C : YardPermit x D u h) : AltVia x (9*m+2) :=
  yard_visit_of shadow_pay yard_fork hx H C

end
end Coverage.Direct
