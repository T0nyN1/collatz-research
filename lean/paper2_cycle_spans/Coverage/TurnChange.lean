import Coverage.TurnStep
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem turn_exists (A : ℕ) : ∃ r e, TurnEven A r e := by
  obtain ⟨r,hr⟩ := first_even A
  obtain ⟨d,hd⟩ := odd_power A r hr.2
  have he := (Guard.climb hd).1
  have ho : d%2=1 := by
    by_contra! hc
    obtain ⟨k,hk⟩ : ∃ k,d=2*k := ⟨d/2,by omega⟩
    rw [hk,mul_left_comm] at he
    have := hr.1
    omega
  exact ⟨r,_,d,ho,hd,he⟩

theorem turn_change {v n c p b : ℕ} (h : TurnCell n c p b) (hv : v%2^n=c) :
    ∃ t e, TurnPass v t e := by
  obtain ⟨r,e,hr⟩ := turn_exists (3^p*(v/2^n)+b)
  exact ⟨_,e,n,c,p,b,v/2^n,r,h,by
    rw [←hv,add_comm, Nat.mod_add_div],rfl,hr⟩

end
end Coverage.Direct
