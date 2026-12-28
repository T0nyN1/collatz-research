import Coverage.ShadeSpace
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def pairAvg (f : ℕ → ℝ) (n : ℕ) := (f (2*n)+f (2*n+1))/2
def tripleAvg (f : ℕ → ℝ) (n : ℕ) := (f (3*n)+f (3*n+1)+f (3*n+2))/3

def rate (s : ℝ) := (2:ℝ)^s/2

theorem rate_pos (s : ℝ) : 0<rate s := by unfold rate;positivity

theorem rate_below (hs : s<1) : rate s<1 := by
  unfold rate
  have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) hs
  rw [Real.rpow_one] at h
  linarith

theorem shade_shrink_of (U : type_of% @shade_unit) :
    ∀ {s : ℝ} {f : ℕ → ℝ}, 0≤s → Light s f →
      Light s (pairAvg f) ∧ total s (pairAvg f)≤rate s*total s f := by
  intro s f hs hf
  unfold Light at hf
  have ev : Summable (fun n => charge s f (2*n)) := hf.comp_injective (arith_inj (by decide : 0<2))
  have od : Summable (fun n => charge s f (2*n+1)) := hf.comp_injective (arith_inj (by decide : 1<2))
  have bound (n : ℕ) : charge s (pairAvg f) n ≤
      rate s*(charge s f (2*n)+charge s f (2*n+1)) := by
    have h0 := U hs (by decide : 0<2) (f (2*n)) n
    have h1 := U hs (by decide : 1<2) (f (2*n+1)) n
    norm_num only [Nat.cast_ofNat,Nat.add_zero] at h0 h1
    unfold charge pairAvg rate
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_right_comm]
    apply le_trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_add_le _ _) (toll_pos s n).le) (by norm_num))
    rw [add_div]
    linarith
  have ha := (ev.add od).mul_left (rate s)
  have hb := Summable.of_nonneg_of_le (charge_nn _ _) bound ha
  refine ⟨hb, (hb.tsum_le_tsum bound ha).trans_eq ?_⟩
  rw [(ev.add od).tsum_mul_left,ev.tsum_add od]
  have he := (HasSum.even_add_odd (f:=charge s f) ev.hasSum od.hasSum).tsum_eq
  rw [←he]
  rfl

theorem shade_shrink (hs : 0≤s) (hf : Light s f) :
    Light s (pairAvg f) ∧ total s (pairAvg f)≤rate s*total s f :=
  shade_shrink_of shade_unit hs hf

end
end Coverage.Shade
