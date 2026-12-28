import Coverage.BorderBranch
import Coverage.TrioFlareWide
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem blaze_trim_of (F : type_of% @first_even) (B : type_of% @border_branch) (A : type_of% @flare_cover_branch) (S : type_of% @flare_strict_branch) (W : type_of% @flare_wide) (G : type_of% @flare_gain)
    {x v g L : ℕ} (p : Meter x v g L) {a t d q u w : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (he : 2*(4^q*u+1)=3*d+1)
    (h : Flank x (a+1) a t) (hw : 3^q*u+1=2*w+1) (ho : w%2=1) :
    (8^87 ∣ w+1 → L+2*q≤t) ∧ (8^118 ∣ w+1 → L+2+2*q≤t) ∧
    (8^124 ∣ w+1 → L+4+2*q≤t) ∧ (8^186 ∣ w+1 → L+9+2*q≤t) := by
  obtain ⟨r,hr⟩ := F w
  obtain ⟨ht,hk,_⟩ := B p hb hd he h hw ho hr
  refine ⟨?_,?_,?_,?_⟩
  · intro ha
    have := A p ha hk
    omega
  · intro ha
    have := S p ha hk
    omega
  · intro ha
    have := W p ha hk
    omega
  intro ha
  have := G p ha hk
  omega

theorem blaze_trim {x v g L : ℕ} (p : Meter x v g L) {a t d q u w : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (he : 2*(4^q*u+1)=3*d+1)
    (h : Flank x (a+1) a t) (hw : 3^q*u+1=2*w+1) (ho : w%2=1) :
    (8^87 ∣ w+1 → L+2*q≤t) ∧ (8^118 ∣ w+1 → L+2+2*q≤t) ∧
    (8^124 ∣ w+1 → L+4+2*q≤t) ∧ (8^186 ∣ w+1 → L+9+2*q≤t) :=
  blaze_trim_of first_even border_branch flare_cover_branch flare_strict_branch flare_wide flare_gain p hb hd he h hw ho

end
end Coverage.Direct
