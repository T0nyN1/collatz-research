import Coverage.SidBack
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem sid_div {p q : ℕ} {u v : ℕ → ℤ} (b : ArcBand p q) (h : ArcRule p q u v)
    (n i : ℕ) (hz : ∀ j < n, v (sidBack p q (i+j+1)) = 0) :
    (3:ℤ)^n ∣ u (sidBack p q i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hm := ih (i+1) (by
      intro j hj
      rw [show i+1+j+1=i+(j+1)+1 by omega]
      exact hz _ (by omega))
    have he := h _ (sid_back_lt b (i+1))
    rw [(sid_back_step b i).1,(show v (sidBack p q (i+1))=0 from hz 0 (by omega)),add_zero] at he
    have hc : IsCoprime (3:ℤ) 2 := ⟨1,-1,by decide⟩
    have hb : IsCoprime ((3:ℤ)^(n+1)) (arcFac p q (sidBack p q (i+1))) := by
      unfold arcFac
      split
      · exact hc.pow_left
      exact hc.pow_left.pow_right (n:=2)
    apply hb.dvd_of_dvd_mul_left
    rw [he,pow_succ']
    exact mul_dvd_mul_left 3 hm
end
end Coverage.Direct
