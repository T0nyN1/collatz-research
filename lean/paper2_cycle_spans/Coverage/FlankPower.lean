import Coverage.FlankOdd
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_power_of (A : type_of% @flank_down) (M : type_of% @flank_move) (B : type_of% @flank_odd)
    {x v g L : ℕ} (p : Meter x v g L) {q d z t : ℕ}
    (hq : 0<q) (hd : 0<d) (hz : z=4^q*d+1) (h : Flank x (3*z-1) z t) :
    L+2*q≤t := by
  induction q generalizing d z t with
  | zero => omega
  | succ q ih =>
    let n := 4^q*d
    have hn : 0<n := by unfold n;positivity
    have ho : z=4*n+1 := by unfold n;rw [hz,pow_succ',mul_assoc]
    rw [ho] at h
    obtain ⟨ha,hb⟩ := A n
    obtain ⟨ht,hk⟩ := M h ha hb (by omega) (by omega)
    by_cases h₀ : q=0
    · have := B p (Or.inr (by omega)) hk
      omega
    have he : 3*n+1=4^q*(3*d)+1 := by unfold n;ring
    have := ih (by omega) (by omega : 0<3*d) he hk
    omega

theorem flank_power {x v g L : ℕ} (p : Meter x v g L) {q d z t : ℕ}
    (hq : 0<q) (hd : 0<d) (hz : z=4^q*d+1) (h : Flank x (3*z-1) z t) :
    L+2*q≤t :=
  flank_power_of flank_down flank_move flank_odd p hq hd hz h

end
end Coverage.Direct
