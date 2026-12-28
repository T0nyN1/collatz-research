import Coverage.SpurBudget
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


set_option maxHeartbeats 900000 in
theorem spur_residue {w l u : ℕ} (hw : w=16*l+1) (hc : w%3=0)
    (hl : 8*u=81*l+4) (hd : u%4=0) :
    ∃ j, w/3-5=486+2^9*j ∧ u/4=233+3^5*j := by
  have h₂ : 32∣l+4 := by
    apply (by decide : Nat.Coprime 32 81).dvd_of_dvd_mul_left
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero hd
    refine ⟨v+10,?_⟩
    calc
      81*(l+4) = 81*l+4+320 := by ring
      _ = 32*(v+10) := by rw [←hl,hv];ring
  have h₃ : 3∣l+4 := by
    apply (by decide : Nat.Coprime 3 16).dvd_of_dvd_mul_left
    rw [show 16*(l+4)=w+63 by rw [hw];ring]
    exact dvd_add (Nat.dvd_of_mod_eq_zero hc) (by decide)
  obtain ⟨k,hk⟩ := (by decide : Nat.Coprime 32 3).mul_dvd_of_dvd_of_dvd h₂ h₃
  clear h₂ h₃ hc hd
  cases k with
  | zero => simp at hk
  | succ j =>
    have h₁ : l=96*j+92 := by omega
    rw [h₁] at hw hl
    have hh : u=4*(233+3^5*j) := by omega
    have hg : w=3*(486+2^9*j+5) := by omega
    refine ⟨j,?_,?_⟩
    · rw [hg,Nat.mul_div_cancel_left _ (by decide),Nat.add_sub_cancel]
    rw [hh,Nat.mul_div_cancel_left _ (by decide)]

set_option maxHeartbeats 700000 in
theorem spur_odd_of (S : type_of% @Coverage.shift) (G : type_of% @spur_source)
    {x w l : ℕ} (H : SpurFunds x w) (hw : w=16*l+1) (hl : l%2=0)
    (hc : w%3=0) : SpurHit x (9*w-5) := by
  have fl (t a k : ℕ) : F t (a+2^t*k)=F t a+3^odds t a*k := (S t a k).2.2
  let y := (81*l+4)/2
  have h2 : 2*y=81*l+4 := by unfold y;omega
  have he : F 5 (9*w-5)=y := by
    rw [show 9*w-5=4+2^5*(9*(l/2)) by omega,fl,
      show F 5 4=2 by decide,show odds 5 4=2 by decide]
    omega
  have ha : F 6 (6*w-5)=y-1 := by
    rw [show 6*w-5=1+2^6*(3*(l/2)) by omega,fl,
      show F 6 1=1 by decide,show odds 6 1=3 by decide]
    omega
  have hb : F 5 (27*w-1)=3*y+2 := by
    rw [show 27*w-1=26+2^5*(27*(l/2)) by omega,fl,
      show F 5 26=8 by decide,show odds 5 26=2 by decide]
    omega
  refine SpurHit.back he ?_
  by_cases h : y%4=0
  · let u := y/4
    have hu : 4*u=y := by unfold u;omega
    have ht : 8*u=81*l+4 := by omega
    have h8 : 8∣l+4 := ⟨u-10*l,by omega⟩
    obtain ⟨c,hec⟩ := h8
    have hec' : l=8*(c-1)+4 := by omega
    refine SpurHit.back (show F 2 y=u by rw [←hu];exact spur_four _) ?_
    have he2 : F 7 (w-5)=u-1 := by
      rw [show w-5=60+2^7*(c-1) by omega,fl,
        show F 7 60=40 by decide,show odds 7 60=4 by decide]
      omega
    have hf2 : F 7 (3*w-1)=3*u+2 := by
      rw [show 3*w-1=194+2^7*(3*(c-1)) by omega,fl,
        show F 7 194=125 by decide,show odds 7 194=4 by decide]
      omega
    by_cases hd : u%4=0
    · obtain ⟨j,hj,hj'⟩ := spur_residue hw hc ht hd
      have h3 : F 9 (w/3-5)=u/4 := by
        rw [hj,fl,show F 9 486=233 by decide,show odds 9 486=5 by decide,hj']
      have h4 : F 2 u=u/4 := by
        simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)] using spur_four (u/4)
      exact ⟨2,by rw [h4,←h3];exact H.third.run 9⟩
    exact G (by omega) hd (by rw [←he2];exact H.one.run 7) (by rw [←hf2];exact H.small.run 7)
  exact G (by omega) h (by rw [←ha];exact H.six.run 6) (by rw [←hb];exact H.big.run 5)

theorem spur_odd {x w l : ℕ} (H : SpurFunds x w) (hw : w=16*l+1) (hl : l%2=0)
    (hc : w%3=0) : SpurHit x (9*w-5) :=
  spur_odd_of Coverage.shift spur_source H hw hl hc

end
end Coverage.Direct
