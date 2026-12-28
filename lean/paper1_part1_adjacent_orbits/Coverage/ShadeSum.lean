import Coverage.ShadeZero
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def sweep (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | j+1 => pairAvg (sweep f j)

theorem shade_sum_of (S : type_of% @shade_shrink) :
    ∀ {s : ℝ} {f : ℕ → ℝ}, 0≤s → s<1 → Light s f →
      (∀ n, Summable (fun j => charge s (sweep f j) n)) ∧
      Summable (fun n => ∑' j, charge s (sweep f j) n) ∧
      (∑' n, ∑' j, charge s (sweep f j) n)≤(1-rate s)⁻¹*total s f := by
  intro s f hs hu hf
  have hp := (rate_pos s).le
  have H : ∀ j, Light s (sweep f j) ∧ total s (sweep f j)≤(rate s)^j*total s f := by
    intro j
    induction j with
    | zero => simpa [sweep] using hf
    | succ j ih =>
      rw [sweep,pow_succ',mul_assoc]
      have ha := S hs ih.1
      exact ⟨ha.1,ha.2.trans (mul_le_mul_of_nonneg_left ih.2 hp)⟩
  have h0 := summable_geometric_of_lt_one hp (rate_below hu)
  have h1 := h0.mul_right (total s f)
  have h2 : Summable (fun j => total s (sweep f j)) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg (charge_nn _ _)) (fun j => (H j).2) h1
  let v : ℕ × ℕ → ℝ := fun p => charge s (sweep f p.1) p.2
  have hv : Summable v := (summable_prod_of_nonneg (fun p => charge_nn _ _ _)).mpr
    ⟨fun j => (H j).1,h2⟩
  let e := Equiv.prodComm ℕ ℕ
  have hw : Summable (v ∘ e) := e.summable_iff.mpr hv
  have ht := (summable_prod_of_nonneg (f:=v ∘ e) (fun p => charge_nn _ _ _)).mp hw
  refine ⟨ht.1,ht.2,?_⟩
  change (∑' n, ∑' j, (v ∘ e) (n,j)) ≤ _
  rw [←hw.tsum_prod]
  change (∑' p, v (e p)) ≤ _
  rw [e.tsum_eq,hv.tsum_prod]
  apply (h2.tsum_le_tsum (fun j => (H j).2) h1).trans_eq
  rw [h0.tsum_mul_right,tsum_geometric_of_lt_one hp (rate_below hu)]

theorem shade_sum (hs : 0≤s) (hu : s<1) (hf : Light s f) :
    (∀ n, Summable (fun j => charge s (sweep f j) n)) ∧
      Summable (fun n => ∑' j, charge s (sweep f j) n) ∧
      (∑' n, ∑' j, charge s (sweep f j) n)≤(1-rate s)⁻¹*total s f :=
  shade_sum_of shade_shrink hs hu hf

end
end Coverage.Shade
