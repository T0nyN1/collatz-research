import Coverage.EndOdd
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem end_rec {u v : ℕ → ℝ} (hp : ∀ k, 0≤u k)
    (he : ∀ k, u (k+1)=(u k+v k)/2) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun k => ha.trans_le (hp k),?_⟩
  intro ε hε
  have h : 0<ε/2 := half_pos hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hv.eventually_lt_const h)
  have hb (j : ℕ) : u (K+j)≤ε/2+(1/2:ℝ)^j*u K := by
    induction j with
    | zero => simpa using (le_add_of_nonneg_left h.le : u K≤ε/2+u K)
    | succ j ih =>
      rw [←Nat.add_assoc,he,pow_succ']
      linarith [hK (K+j) (by omega)]
  have ht : Tendsto (fun j : ℕ => (1/2:ℝ)^j*u K) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ)≤1/2 by norm_num) (by norm_num)).mul_const (u K)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (ht.eventually_lt_const h)
  apply eventually_atTop.mpr
  refine ⟨K+J,fun n hn => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show K≤n by omega)
  linarith [hb j,hJ j (by omega)]

end
end Coverage.Shade
