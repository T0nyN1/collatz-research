import Coverage.AffineEndpoint
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

def farePair (d x p k n : ℕ) :=
  clockFare k (d*n+x)+clockFare k (d*(n+p)+x)

theorem farePair_nn (d x p k n : ℕ) : 0≤farePair d x p k n :=
  add_nonneg (fare_nn _ _) (fare_nn _ _)

theorem same_tail (hi : i ≤ k) (ht : orbit T i a=orbit T i b)
    (hw : odds i a=odds i b) : odds k a=odds k b := by
  have hf (x : ℕ) : odds k x=odds i x+odds (k-i) (orbit T i x) := by
    rw [←Coverage.odds_join,Nat.add_sub_of_le hi]
  rw [hf a,hf b,ht,hw]

theorem fare_pair_gap (hi : i ≤ k) (hj : j≤k) (d x p n : ℕ) (hd : 0<d) (hn : 0<n) :
    |log ((↑(d*n+x:ℕ):ℝ)+clockFare i (d*n+x))-
      log ((↑(d*(n+p)+x:ℕ):ℝ)+clockFare j (d*(n+p)+x))| ≤
        ((p:ℝ)+farePair d x p k n)/n := by
  let a := d*n+x
  let b := d*(n+p)+x
  have hu : (d:ℝ)*n≤a := by exact_mod_cast (show d*n≤a from Nat.le_add_right _ _)
  have hv : (b:ℝ)=a+(d:ℝ)*p := by exact_mod_cast (show b=a+d*p by unfold a b;ring)
  have hg : (d:ℝ)*n≤b := by rw [hv];exact hu.trans (le_add_of_nonneg_right (by positivity))
  have hr : |((a:ℝ)+clockFare i a)-(b+clockFare j b)| ≤
      (d:ℝ)*p+farePair d x p k n := by
    change _ ≤ (d:ℝ)*p+(clockFare k a+clockFare k b)
    have hm : clockFare i a≤clockFare k a := fare_mono a hi
    have hq : clockFare j b≤clockFare k b := fare_mono b hj
    rw [hv,abs_le]
    constructor <;> linarith only [hm,hq,fare_nn i a,fare_nn j b,
      show (0:ℝ)≤(d:ℝ)*p by positivity]
  apply (affine_difference (by positivity : (0:ℝ)<(d:ℝ)*n)
    (hu.trans (le_add_of_nonneg_right (fare_nn i a)))
    (hg.trans (le_add_of_nonneg_right (fare_nn j b))) hr).trans
  have h1 : (1:ℝ)≤d := by exact_mod_cast hd
  have h2 := mul_le_mul_of_nonneg_right h1 (farePair_nn d x p k n)
  field_simp
  linarith only [h2]

theorem affine_loss_of (E : type_of% @affine_endpoint) (S : type_of% @affine_slope)
    (B : type_of% @affine_bound) :
    ∀ {d x p k n : ℕ}, 0<d → spilled d x p k n →
    (n:ℝ)≤(clockC k:ℝ)*((p:ℝ)+farePair d x p k n) := by
  intro d x p k n hd hs
  by_cases hn : n=0
  · rw [hn,Nat.cast_zero]
    exact mul_nonneg (by positivity) (add_nonneg (by positivity) (farePair_nn _ _ _ _ _))
  obtain ⟨hi,hj⟩ := hs
  unfold late at hj
  obtain ⟨u,hu,v,hv,he⟩ := not_not.mp hj
  have hu' := Nat.le_of_lt_succ (mem_range.mp hu)
  have hv' := Nat.le_of_lt_succ (mem_range.mp hv)
  have hne : ¬(u=v ∧ odds u (d*n+x)=odds v (d*(n+p)+x)) := by
    rintro ⟨rfl,hw⟩
    apply hi
    unfold weightGap Pay.width
    rw [same_tail hu' he hw]
    simp
  have hs := S (clockC_low k) (B k) ((odds_time _ _).trans hu')
    ((odds_time _ _).trans hv') hne
  have hn' := Nat.pos_of_ne_zero hn
  rw [E (by positivity) (by positivity) he] at hs
  have h := hs.trans (mul_le_mul_of_nonneg_left (fare_pair_gap hu' hv' d x p n hd hn')
    (by positivity))
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at h
  exact h

theorem affine_loss (hd : 0<d) (hs : spilled d x p k n) :
    (n:ℝ)≤(clockC k:ℝ)*((p:ℝ)+farePair d x p k n) :=
  affine_loss_of affine_endpoint affine_slope affine_bound hd hs

end
end Coverage.Shade
