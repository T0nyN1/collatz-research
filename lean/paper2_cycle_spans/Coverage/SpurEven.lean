import Coverage.SpurBudget
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


theorem spur_even_of (S : type_of% @Coverage.shift) (G : type_of% @spur_source)
    {x w l : ℕ} (H : SpurFunds x w) (hw : w=16*l+1) (hl : l%2=1) :
    SpurHit x (9*w-5) := by
  have fl (t a k : ℕ) : F t (a+2^t*k)=F t a+3^odds t a*k := (S t a k).2.2
  let y := (27*l+1)/2
  have h2 : 2*y=27*l+1 := by unfold y;omega
  have he : F 5 (9*w-5)=y := by
    rw [show 9*w-5=148+2^5*(9*(l/2)) by omega,fl,
      show F 5 148=14 by decide,show odds 5 148=1 by decide]
    omega
  have ha : F 6 (2*w-5)=y-1 := by
    rw [show 2*w-5=29+2^6*(l/2) by omega,fl,
      show F 6 29=13 by decide,show odds 6 29=3 by decide]
    omega
  have hb : F 5 (3*w-1)=3*y+2 := by
    rw [show 3*w-1=50+2^5*(3*(l/2)) by omega,fl,
      show F 5 50=44 by decide,show odds 5 50=3 by decide]
    omega
  refine SpurHit.back he ?_
  by_cases h : y%4=0
  · have hh : l%8=5 := by omega
    have hc : F 7 (w-5)=y/4 := by
      rw [show w-5=76+2^7*(l/8) by omega,fl,
        show F 7 76=17 by decide,show odds 7 76=3 by decide]
      omega
    have hp : F 2 y=y/4 := by
      change T (T y)=y/4
      unfold T;split_ifs <;> omega
    exact ⟨2,by rw [hp,←hc];exact H.one.run 7⟩
  exact G (by omega) h (by rw [←ha];exact H.two.run 6) (by rw [←hb];exact H.small.run 5)

theorem spur_even {x w l : ℕ} (H : SpurFunds x w) (hw : w=16*l+1) (hl : l%2=1) :
    SpurHit x (9*w-5) :=
  spur_even_of Coverage.shift spur_source H hw hl

end
end Coverage.Direct
