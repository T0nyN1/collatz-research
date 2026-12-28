import Coverage.ShadeFence
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

theorem shade_squeeze {x y : ℝ} (hy : 0≤y) (h : ∀ ε : ℝ, 0<ε → x≤(1+ε)*y) :
    x≤y := by
  by_contra! hi
  let ε := (x-y)/(y+1)
  have hp : 0<ε := div_pos (by linarith) (by linarith)
  have ha : ε*(y+1)=x-y := div_mul_cancel₀ _ (by linarith)
  nlinarith [h ε hp]

theorem shade_linear_of (N : type_of% @shade_near) (F : type_of% @shade_fence) :
    ∀ {H : ℕ → ℝ}, Scalable H → ∀ n, H n=n*H 1 := by
  intro H h n
  by_cases hn : 1≤n
  · have hp : 0≤n*H 1 := mul_nonneg (by positivity) (h.1 _)
    apply le_antisymm
    · refine shade_squeeze hp ?_
      intro ε he
      obtain ⟨a,b,ha,hb,hq,ht⟩ := N ε he
      exact (F h ha hb hq hn).1.trans (mul_le_mul_of_nonneg_right ht.le hp)
    · refine shade_squeeze (h.1 _) ?_
      intro ε he
      obtain ⟨a,b,ha,hb,hq,ht⟩ := N ε he
      exact (F h ha hb hq hn).2.trans (mul_le_mul_of_nonneg_right ht.le (h.1 _))
  rw [show n=0 by omega]
  have hf := h.2.2.1 0
  norm_num at hf ⊢
  linarith

theorem shade_linear {H : ℕ → ℝ} (h : Scalable H) (n : ℕ) : H n=n*H 1 :=
  shade_linear_of shade_near shade_fence h n

end
end Coverage.Shade
