import Coverage.AltCompanion
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem alt_quad {d B w v k c : ℕ} (hB : 0<B)
    (hd : Nat.Coprime B d) (hv : v<B)
    (hw : d*w=B*k+7) (hc : d*v=B*c+7) :
    ∃ j,w=v+B*j ∧ k=c+d*j := by
  have he : d*w ≡ d*v [MOD B] := by rw [hw,hc];simp [Nat.ModEq,Nat.add_mod]
  have hf : w ≡ v [MOD B] := Nat.ModEq.cancel_left_of_coprime hd he
  have hg : w=v+B*(w/B) := by
    unfold Nat.ModEq at hf
    rw [Nat.mod_eq_of_lt hv] at hf
    simpa only [hf] using (Nat.mod_add_div w B).symm
  refine ⟨_,hg,Nat.mul_left_cancel hB ?_⟩
  suffices h : B*k+7=B*(c+d*(w/B))+7 by omega
  conv => lhs; rw [←hw,hg]
  calc
    d * (v+B*(w/B)) = d*v+B*(d*(w/B)) := by ring
    _ = B*(c+d*(w/B))+7 := by rw [hc];ring

end
end Coverage.Direct
