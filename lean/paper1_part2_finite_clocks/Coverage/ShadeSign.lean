import Coverage.ShadePrimitive
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem shade_sign_of (S : type_of% @shade_shrink) :
    ∀ {s : ℝ} {f g : ℕ → ℝ}, 0≤s → s<1 → (∀ n, 0≤g n) →
      pairAvg f=f → Light s (fun i => f i-g i) → ∀ n, 0≤f n := by
  intro s f g hs hu hg he hf
  let a (n : ℕ) := max (-f n) 0
  have hp (n : ℕ) : 0≤a n := le_max_right _ _
  have hb (n : ℕ) : -f n≤a n := le_max_left _ _
  have ha : Light s a := by
    apply hf.cut
    intro n
    rw [abs_of_nonneg (hp n)]
    apply max_le _ (abs_nonneg _)
    linarith [neg_le_abs (f n-g n),hg n]
  obtain ⟨hx,hy⟩ := S hs ha
  have hm : total s a ≤ total s (pairAvg a) := by
    apply Summable.tsum_le_tsum _ ha hx
    intro n
    have hh := congrFun he n
    unfold pairAvg at hh
    have hn : a n≤pairAvg a n := by
      unfold pairAvg
      apply max_le
      · linarith [hb (2*n),hb (2*n+1)]
      · linarith [hp (2*n),hp (2*n+1)]
    unfold charge
    rw [abs_of_nonneg (hp n),abs_of_nonneg ((hp n).trans hn)]
    exact div_le_div_of_nonneg_right hn (toll_pos _ _).le
  intro n
  by_contra! hn
  have hz : 0<total s a := by
    unfold Light at ha
    exact ha.tsum_pos (charge_nn _ _) n
      (div_pos (abs_pos.mpr (show a n≠0 by linarith [hb n])) (toll_pos _ _))
  exact (mul_lt_of_lt_one_left hz (rate_below hu)).not_ge (hm.trans hy)

theorem shade_sign (hs : 0≤s) (hu : s<1) (hg : ∀ n, 0≤g n) (he : pairAvg f=f)
    (hf : Light s (fun i => f i-g i)) : ∀ n, 0≤f n :=
  shade_sign_of shade_shrink hs hu hg he hf

end
end Coverage.Shade
