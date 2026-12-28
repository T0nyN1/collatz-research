import Coverage.ShadeOdd
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def stem (p : ℕ × ℕ) : ℕ := 2^p.1*(2*p.2+1)

theorem stem_split (n : ℕ) : ∃ p, stem p=n+1 := by
  obtain ⟨a,b,hb,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero n) 2 (by decide)
  refine ⟨(a,b/2),?_⟩
  change 2^a*(2*(b/2)+1)=n+1
  rw [show 2*(b/2)+1=b by omega,←he]

theorem stem_drop (hf : Steady f) (a b : ℕ) : f (2^a*(2*b+1))=f (2*b+1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ',mul_assoc,hf.1 _ (by positivity),ih]

theorem stem_weight (hs : 0<s) (a b : ℕ) :
    ((2:ℝ)^s)^a*toll s b ≤ toll s (2^a*(2*b+1)) := by
  unfold toll
  rw [←Real.rpow_mul_natCast (by norm_num),mul_comm s,Real.rpow_natCast_mul (by norm_num),
    ←Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hs.le
  push_cast
  nlinarith [show 0≤(2:ℝ)^a*b by positivity]

theorem shade_lift (hs : 0<s) (hf : Steady f) {c : ℝ}
    (ho : Light s (fun n => c-f (2*n+1))) :
    Light s (fun n => c-f n) := by
  let v := charge s (fun n => c-f (2*n+1))
  have hv : Summable v := ho
  let r := ((2:ℝ)^s)⁻¹
  have hr : 0≤r := by unfold r;positivity
  have h2 : 1<(2:ℝ)^s := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hs
  have hr1 : r<1 := inv_lt_one_of_one_lt₀ h2
  let w : ℕ × ℕ → ℝ := fun p => r^p.1*v p.2
  have hw : Summable w := by
    have hw0 : 0≤w := fun p => mul_nonneg (pow_nonneg hr _) (charge_nn _ _ _)
    apply (summable_prod_of_nonneg hw0).mpr
    refine ⟨fun j => hv.mul_left (r^j),?_⟩
    simp only [w,hv.tsum_mul_left]
    exact (summable_geometric_of_lt_one hr hr1).mul_right (∑' n, v n)
  have he (p : ℕ × ℕ) : charge s (fun n => c-f n) (stem p) ≤ w p := by
    rcases p with ⟨a,b⟩
    simp only [stem,w,v,r,charge,stem_drop hf,inv_pow]
    apply le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (by
      have := toll_pos s b
      positivity) (stem_weight hs a b))
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring)
  choose j hj using stem_split
  have hj' : Function.Injective j := by
    intro m n e
    have ha := hj m
    rw [e,hj n] at ha
    omega
  unfold Light
  apply (summable_nat_add_iff (f:=charge s (fun n => c-f n)) 1).mp
  refine Summable.of_nonneg_of_le (fun n => charge_nn s (fun n => c-f n) (n+1)) ?_ (hw.comp_injective hj')
  intro n
  rw [←hj n]
  exact he _

end
end Coverage.Shade
