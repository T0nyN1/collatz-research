import Coverage.AffineLoss
import Coverage.AffineTotal
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

theorem farePair_total (A : type_of% @affine_total) (hd : Odd d) (k x p : ℕ) :
    (∑ n ∈ range (2^k),farePair d x p k n) + 2^k=(8/3:ℝ)^k := by
  have he (n : ℕ) : d*(n+p)+x=d*n+(d*p+x) := by ring
  simp only [farePair,he,sum_add_distrib,(A hd _ _).2]
  ring

theorem spill_index (P : type_of% @affine_loss) (hd : 0<d) (k t x p : ℕ) :
    let h : ℝ := hits (spilled d x p t) k
    h^2≤2*clockC t*(p*h+((∑ n ∈ range (2^k),farePair d x p t n)+2^k)) := by
  let s := (range (2^k)).filter (spilled d x p t)
  have hc : (1:ℝ) ≤ clockC t := by exact_mod_cast (show 1≤clockC t by
    have := clockC_low t;omega)
  have hu : (s.card:ℝ)≤2^k := by
    exact_mod_cast (card_le_card (filter_subset _ _ : s ⊆ range (2^k))).trans_eq (card_range _)
  have ha := sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : s ⊆ range (2^k))
    (fun n _ _ => farePair_nn d x p t n)
  have hb := sum_le_sum (s:=s) (fun n hn => P hd (mem_filter.mp hn).2)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (s.card:ℝ)] at hb
  have hh : (s.card:ℝ)^2≤2*∑ n ∈ s, ((n:ℝ)+1) := by exact_mod_cast (index_price s)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
  have h1 := hu.trans (le_mul_of_one_le_left (show (0:ℝ)≤2^k by positivity) hc)
  change (s.card:ℝ)^2≤2*(clockC t:ℝ)*
    ((p:ℝ)*s.card+((∑ n ∈ range (2^k),farePair d x p t n)+2^k))
  linarith only [hb,hh,h1,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) (clockC t))]

theorem affine_spill_of (P : type_of% @affine_loss) (A : type_of% @affine_total) :
    ∀ {d : ℕ}, Odd d → ∀ k x p,
    let h : ℝ := hits (spilled d x p k) k
    h^2≤2*clockC k*(p*h+(8/3:ℝ)^k) := by
  intro d hd k x p
  have hd' : 0<d := by rw [Nat.odd_iff] at hd;omega
  have h := spill_index P hd' k k x p
  rw [farePair_total A hd] at h
  exact h

theorem affine_spill (hd : Odd d) (k x p : ℕ) :
    let h : ℝ := hits (spilled d x p k) k
    h^2≤2*clockC k*(p*h+(8/3:ℝ)^k) :=
  affine_spill_of affine_loss affine_total hd k x p

end
end Coverage.Shade
