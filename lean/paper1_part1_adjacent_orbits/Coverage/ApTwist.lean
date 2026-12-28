import Coverage.ApSeven
import Coverage.ApLadder
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem short_splices (hf : Preserved f) :
    strand (oddRow f) 2 1 = strand (oddRow f) 3 2 ∧
    strand (oddRow f) 3 0 = strand (oddRow f) 4 0 ∧
    strand (oddRow f) 4 2 = oddRow f ∧
    strand (oddRow f) 2 0 = row f ∧ oddRow f = strand f 3 2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · funext n
    unfold strand
    rw [hf.short_odd (2*n+1)]
    unfold oddRow
    congr 1
    omega
  · funext n
    unfold strand
    rw [hf.short_odd (4*n+0),show 3*(4*n+0)+2=2*(2*(3*n+0)+1) by omega,hf.fold_two]
    rfl
  · funext n
    unfold strand
    rw [hf.short_odd (4*n+2),show 3*(4*n+2)+2=2*(2*(3*n+2)) by omega,
      hf.fold_two,hf.fold_two,hf.short_odd n]
  · funext n
    unfold strand row
    rw [hf.short_odd,show 3*(2*n+0)+2=2*(3*n+1) by omega,hf.fold_two]
  · exact funext (hf.short_odd)

theorem ap_twist_of (L : type_of% @ap_ladder) :
    ∀ {f : ℕ → ℝ}, Preserved f → HPeriod (oddRow f) 1 → Light 1 (defect f) := by
  intro f hf h
  obtain ⟨e1,e2,e3,e4,e5⟩ := short_splices hf
  have h1 := L h (d:=2) (x:=0) (y:=1) (by decide) (by decide)
  have h2 := L h (d:=3) (x:=2) (y:=0) (by decide) (by decide)
  have h3 := L h (d:=4) (x:=0) (y:=2) (by decide) (by decide)
  rw [e4,e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have he := (h1.trans h2).trans h3
  rw [e5] at he
  exact he

theorem ap_twist (hf : Preserved f) (h : HPeriod (oddRow f) 1) :
    Light 1 (defect f) :=
  ap_twist_of ap_ladder hf h

end
end Coverage.Shade
