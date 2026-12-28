import Coverage.TrioQuiet
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem trio_div {p q M t : ℕ} {r : ℕ → ℕ} {f g u v : ℕ → ℤ}
    (d : TrioPath p q M t r) (x : ArcRule p q f g) (y : ArcRule p q u v)
    (he : ∀ i<t, g (r i)=v (r i)) : (3:ℤ)^t ∣ f (r t)-u (r t) := by
  suffices h : ∀ n≤t, (3:ℤ)^n ∣ f (r n)-u (r n) from h _ le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : IsCoprime (3:ℤ) 2 := ⟨1,-1,by decide⟩
    have hb : IsCoprime ((3:ℤ)^(n+1)) (arcFac p q (r n)) := by
      unfold arcFac
      split
      · exact hc.pow_left
      exact hc.pow_left.pow_right (n:=2)
    apply hb.dvd_of_dvd_mul_left
    rw [d.step,mul_sub,x _ (d.valid _),y _ (d.valid _),he _ hn,add_sub_add_right_eq_sub,
        ←mul_sub,pow_succ']
    exact mul_dvd_mul_left 3 (ih (by omega))
end
end Coverage.Direct
