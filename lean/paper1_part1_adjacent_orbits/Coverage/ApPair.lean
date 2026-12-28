import Coverage.ApWhole
import Coverage.ApLadder
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_pair_of (W : type_of% @ap_whole) (L : type_of% @ap_ladder) :
    ∀ {f : ℕ → ℝ} {d x p : ℕ}, HPeriod f p → p.Coprime d → x<d →
    (∀ i, f (d*i+x)=f (d*i+x+1)) → HPeriod f 1 := by
  intro f d x p h hc hx he
  have hd : 0<d := by omega
  apply W hd
  intro i _
  obtain ⟨y,hi,hy⟩ := Nat.chineseRemainder hc i x
  have h1 := L h hd hi.symm
  have h2 := L h hd (hi.add_right 1)
  have hp : strand f d y = strand f d (y+1) := by
    funext n
    have ht : y%d=x := Eq.trans hy (Nat.mod_eq_of_lt hx)
    have hdv : y=d*(y/d)+x := by rw [←ht];exact (Nat.div_add_mod y d).symm
    unfold strand
    rw [←add_assoc,hdv,←add_assoc,←Nat.mul_add]
    exact he _
  rw [hp] at h1
  have h3 := h1.trans h2
  unfold HNear strand at h3
  unfold strand
  simpa only [add_assoc] using h3

theorem ap_pair (h : HPeriod f p) (hc : p.Coprime d) (hx : x<d)
    (he : ∀ i, f (d*i+x)=f (d*i+x+1)) : HPeriod f 1 :=
  ap_pair_of ap_whole ap_ladder h hc hx he

end
end Coverage.Shade
