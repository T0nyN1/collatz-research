import Coverage.ShadeRigid
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def defect (f : ℕ → ℝ) (i : ℕ) := row f i-f (3*i+2)
def turnError (f : ℕ → ℝ) (i : ℕ) := f (2*i+1)-row f i

theorem defect_even (hf : Steady f) (n : ℕ) :
    row f (2*n)-row f n=defect f (2*n) := by
  unfold defect row
  rw [show 3*(2*n)+2=2*(3*n+1) by omega,hf.1 _ (by omega)]

theorem defect_odd (hf : Steady f) (n : ℕ) :
    row f (2*n+1)-row f n= -defect f n := by
  unfold defect row
  rw [show 3*(2*n+1)+1=2*(3*n+2) by omega,hf.1 _ (by omega)]
  ring

theorem turn_light (hf : Steady f) (h : Light s (defect f)) : Light s (turnError f) := by
  apply h.cut
  intro n
  unfold turnError defect row
  rcases hf.2 n with e|e
  · rw [e,sub_self,abs_zero];exact abs_nonneg _
  · rw [e,abs_sub_comm]

theorem shade_pair_of (U : type_of% @shade_unit) :
    ∀ {s : ℝ} {f : ℕ → ℝ}, 0≤s → Steady f → Light s (defect f) →
    Light s (fun n => pairAvg (row f) n-row f n) ∧
      total s (fun n => pairAvg (row f) n-row f n)≤
        ((2:ℝ)^s+1)/2*total s (defect f) := by
  intro s f hs hf hd
  unfold Light at hd
  let t := charge s (defect f)
  have ht : Summable t := hd
  have h0 : Summable (fun n => t (2*n)) := ht.comp_injective (arith_inj (by decide : 0<2))
  have h1 : Summable (fun n => t (2*n+1)) := ht.comp_injective (arith_inj (by decide : 1<2))
  have left : (∑' n, t (2*n))≤∑' n, t n := by
    rw [(HasSum.even_add_odd (f:=t) h0.hasSum h1.hasSum).tsum_eq]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => charge_nn _ _ _)
  have estimate (n : ℕ) : charge s (fun i => pairAvg (row f) i-row f i) n ≤
      ((2:ℝ)^s*t (2*n)+t n)*(1/2) := by
    have a := U hs (by decide : 0<2) (defect f (2*n)) n
    norm_num only [Nat.cast_ofNat,Nat.add_zero] at a
    have eq : pairAvg (row f) n-row f n=(defect f (2*n)+ -defect f n)/2 := by
      unfold pairAvg
      linarith [defect_even hf n,defect_odd hf n]
    simp only [t,charge]
    rw [eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_right_comm]
    have h2 := div_le_div_of_nonneg_right (abs_add_le (defect f (2*n)) (-defect f n))
      (toll_pos s n).le
    rw [abs_neg,add_div] at h2
    linarith
  have e := ((h0.mul_left ((2:ℝ)^s)).add ht).mul_right (1/2)
  have hq := Summable.of_nonneg_of_le (charge_nn _ _) estimate e
  refine ⟨hq,(hq.tsum_le_tsum estimate e).trans ?_⟩
  rw [((h0.mul_left ((2:ℝ)^s)).add ht).tsum_mul_right,
      (h0.mul_left ((2:ℝ)^s)).tsum_add ht,h0.tsum_mul_left]
  change _ ≤ ((2:ℝ)^s+1)/2*(∑' n, t n)
  linarith [mul_le_mul_of_nonneg_left left (by positivity : (0:ℝ)≤(2:ℝ)^s)]

theorem shade_pair (hs : 0≤s) (hf : Steady f) (hd : Light s (defect f)) :
    Light s (fun n => pairAvg (row f) n-row f n) ∧
      total s (fun n => pairAvg (row f) n-row f n)≤
        ((2:ℝ)^s+1)/2*total s (defect f) := shade_pair_of shade_unit hs hf hd

end
end Coverage.Shade
