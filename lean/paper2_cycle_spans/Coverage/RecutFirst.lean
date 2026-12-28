import Coverage.RecutLow
import Coverage.RecutLand
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem recut_first_of (B : type_of% @recut_land) (P : type_of% @recut_price) (A : type_of% @recut_low)
    {x J s d : ℕ} (r : Recut x J s d) {i h j : ℕ}
    (h₀ : 0<j) (hj : j≤s) (he : F i d=F h (3^j*d)) (hp : 2<F i d) : i+j≤h := by
  have hc := r.core
  have hd : 2≤d := by omega
  obtain ⟨hs,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := B r
  · exact A r.least hd h₁ h₂ hs hj he hp
  have hz : 2≤3^j*d := le_trans hd (Nat.le_mul_of_pos_left _ (by positivity))
  have hh : F (J-s) (3^(s-j)*(3^j*d)-1)=1 := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
    exact h₂
  have := P (k:=s-j) r.least hz (Or.inr ⟨h₁.trans ⟨i,h,he⟩,hh⟩)
  omega

theorem recut_first {x J s d : ℕ} (r : Recut x J s d) {i h j : ℕ}
    (h₀ : 0<j) (hj : j≤s) (he : F i d=F h (3^j*d)) (hp : 2<F i d) : i+j≤h :=
  recut_first_of recut_land recut_price recut_low r h₀ hj he hp

end
end Coverage.Direct
