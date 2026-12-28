import Coverage.RecutHigh
import Coverage.RecutLand
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem recut_second_of (B : type_of% @recut_land) (P : type_of% @recut_price) (A : type_of% @recut_high)
    {x J s d : ℕ} (r : Recut x J s d) {i h j : ℕ}
    (h₀ : 0<j) (hj : j≤s) (he : F i (3^s*d-1)=F h (3^(s-j)*d-1))
    (hp : 2<F i (3^s*d-1)) : i+j≤h := by
  have hc := r.core
  have hd : 2≤d := by omega
  obtain ⟨hs,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := B r
  · have := P (k:=s-j) r.least hd (Or.inl ⟨h₁.trans ⟨i,h,he⟩,h₂⟩)
    omega
  exact A r.least hd h₁ h₂ hs hj he hp

theorem recut_second {x J s d : ℕ} (r : Recut x J s d) {i h j : ℕ}
    (h₀ : 0<j) (hj : j≤s) (he : F i (3^s*d-1)=F h (3^(s-j)*d-1))
    (hp : 2<F i (3^s*d-1)) : i+j≤h :=
  recut_second_of recut_land recut_price recut_high r h₀ hj he hp

end
end Coverage.Direct
