import Coverage.ValePoly
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.Sep Nat

def valeU (z : ℝ) := 35*(z-1)/(z+1)
def valeZ (z : ℝ) := valeU z^2-1225

theorem vale_coordinates {z : ℝ} (h : ValeEnd z) : ∃ u : ℤ, valeU z = u := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,by norm_num [valeU]⟩
  · exact ⟨5,by norm_num [valeU]⟩
  exact ⟨7,by norm_num [valeU]⟩

theorem vale_jac {z : ℝ} (hz : 0 < z) :
    HasDerivAt valeU (-valeZ z/(70*z)) z := by
  have hc := hasDerivAt_id' z
  have hh := (((hc.sub_const 1).const_mul 35).div (hc.add_const 1)
    (by positivity : z+1 ≠ 0))
  unfold valeZ valeU
  convert hh using 1
  field_simp
  ring

theorem vale_z_of (P0 : type_of% @vale_poly) {d j : ℕ} (hj : 2*j+1 ≤ d) :
    ValePrim d (fun z => valeZ z^(j+1)) 0 := by
  obtain ⟨P,hP,hp⟩ := P0 (i:=0) (j:=j) (d:=d) (by omega)
  refine ⟨fun z => -70*P (valeU z),0,le_rfl,le_rfl,?_,?_⟩
  · intro z hz
    have h := ((hP (valeU z)).comp z (vale_jac hz)).const_mul (-70:ℝ)
    simp only [pow_zero,one_mul,Function.comp_def] at h
    convert h using 1
    unfold valeZ
    field_simp
    ring
  intro z hz
  obtain ⟨u,hu⟩ := vale_coordinates hz
  simp only [zero_mul,sub_zero,hu]
  simpa using (hp u).smul (-70)

theorem vale_z {d j : ℕ} (hj : 2*j+1 ≤ d) :
    ValePrim d (fun z => valeZ z^(j+1)) 0 :=
  vale_z_of vale_poly hj
end
end Coverage.Direct
