import InverseOpt
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1500000

namespace InverseOpt
open Collatz InverseBarrier InverseBudget

def factor (x : ℕ) : ℚ := 1 + cost x/3
theorem fac_ge (x : ℕ) : 1 ≤ factor x := by
  unfold factor cost
  exact le_add_of_nonneg_right (by positivity)

/-- The extra 5n allows finite trajectories, with no condition on future collisions. -/
theorem harm (S : Finset ℕ)
    (pack : ∀ j : ℕ, (S.filter (fun x => x < 32^j)).card ≤ 29^j + 2*27^j + 5*j)
    (n t : ℕ) (lo : ∀ x ∈ S, 32^n ≤ x) (hi : ∀ x ∈ S, x < 32^(n+t)) :
    ∑ x ∈ S, cost x ≤ 940*q^n := by
  induction t generalizing n S with
  | zero =>
    have e : S = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => (hi x hx).not_ge (lo x hx))
    rw [e,Finset.sum_empty]; unfold q; positivity
  | succ t ih =>
    let P := fun x => x < 32^(n+1)
    let A := S.filter P
    let B := S.filter (fun x => ¬ P x)
    have pack' (j : ℕ) : (B.filter (fun x => x < 32^j)).card ≤ 29^j + 2*27^j + 5*j := by
      apply le_trans _ (pack j)
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have a : A.card ≤ 88*29^n := by
      have h := pack (n+1)
      change A.card ≤ _ at h
      rw [pow_succ,pow_succ] at h
      have z := Nat.pow_le_pow_left (by decide : 27 ≤ 29) n
      have e := Nat.lt_pow_self (n:=n) (by decide : 1 < 29)
      omega
    have v : ∑ x ∈ A, cost x ≤ 88*q^n := by
      calc
        _ ≤ ∑ _ ∈ A, (1:ℚ)/(32^n) :=
          Finset.sum_le_sum (fun x hx => one_div_le_one_div_of_le (by positivity)
            (show (32:ℚ)^n ≤ x by exact_mod_cast lo x (Finset.mem_filter.mp hx).1))
        _ = (A.card:ℚ)*(1/32^n) := by simp
        _ ≤ ((88:ℚ)*29^n)*(1/32^n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast a) (by positivity)
        _ = _ := by unfold q; rw [div_pow]; ring
    have b := ih B pack' (n+1)
      (fun x hx => le_of_not_gt (Finset.mem_filter.mp hx).2)
      (fun x hx => by rw [show n+1+t=n+t.succ by omega];exact hi x (Finset.mem_filter.mp hx).1)
    rw [← Finset.sum_filter_add_sum_filter_not S P cost]
    refine (add_le_add v b).trans ?_
    rw [pow_succ]
    have nq : 0 ≤ q^n := by unfold q; positivity
    unfold q
    unfold q at nq
    linarith

theorem prod_sum (S : Finset ℕ) :
    (1 - (∑ x ∈ S, cost x)/3)*(∏ x ∈ S, factor x) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha,← mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_right
    · unfold factor
      have x : 0 ≤ cost a := by unfold cost; positivity
      have y : 0 ≤ ∑ x ∈ S, cost x := Finset.sum_nonneg fun x _ => by unfold cost; positivity
      nlinarith
    · exact Finset.prod_nonneg (fun i _ => (by linarith [fac_ge i]))

def bound : ℕ := 32^66

theorem high (S : Finset ℕ)
    (pack : ∀ j : ℕ, (S.filter (fun x => x < 32^j)).card ≤ 29^j + 2*27^j + 5*j)
    (lo : ∀ x ∈ S, bound ≤ x) : (∏ x ∈ S, factor x) < 2 := by
  have c := harm S pack 66 (∑ x ∈ S, x) lo (by
    intro x hx
    have h : x ≤ ∑ t ∈ S, t := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hx
    exact lt_of_le_of_lt (by omega : x ≤ 66 + ∑ t ∈ S, t)
      (Nat.lt_pow_self (by decide : 1 < 32)))
  have d : 940*q^66 < (3:ℚ)/2 := by unfold q; norm_num
  have e := prod_sum S
  by_contra! h
  have u := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - (∑ x ∈ S,cost x)/3 by linarith)
  linarith

theorem simple (m D : ℕ) (hm : 0 < m) (hD : m ≤ D) :
    (m:ℚ)*(∏ x ∈ Finset.Ico m D, factor x) ≤ D := by
  induction D with
  | zero => omega
  | succ D ih =>
    by_cases h : m = D+1
    · rw [h]; simp
    have le : m ≤ D := by omega
    have z : 0 < (D:ℚ) := by exact_mod_cast (show 0 < D by omega)
    rw [Finset.prod_Ico_succ_top le,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (ih le) (show 0 ≤ factor D by linarith [fac_ge D])).trans
    unfold factor cost
    push_cast
    field_simp
    linarith

theorem product_bound (m : ℕ) (hm : 0 < m) (S : Finset ℕ)
    (pack : ∀ j : ℕ, (S.filter (fun x => x < 32^j)).card ≤ 29^j + 2*27^j + 5*j)
    (lo : ∀ x ∈ S, m ≤ x) : (m:ℚ)*(∏ x ∈ S, factor x) < 2*(max m bound:ℕ) := by
  let P := fun x => x < bound
  let A := S.filter P
  let B := S.filter (fun x => ¬ P x)
  let C := Finset.Ico m (max m bound)
  have hsub : A ⊆ C := by
    intro x hx
    obtain ⟨h,t⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Ico.mpr ⟨lo x h,lt_of_lt_of_le t (le_max_right _ _)⟩
  have aux (Z : Finset ℕ) : 1 ≤ ∏ x ∈ Z, factor x :=
    Finset.prod_induction factor (fun z => 1 ≤ z)
      (fun a b ha hb => by nlinarith) le_rfl (fun i _ => fac_ge i)
  have hlow : (m:ℚ)*(∏ x ∈ A, factor x) ≤ (max m bound:ℕ) := by
    apply le_trans _ (simple m _ hm (le_max_left _ _))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hprod : (∏ x ∈ C, factor x) = (∏ x ∈ C \ A, factor x)*(∏ x ∈ A, factor x) :=
      (Finset.prod_sdiff hsub).symm
    rw [show Finset.Ico m (max m bound)=C from rfl,hprod]
    simpa using mul_le_mul_of_nonneg_right (aux (C \ A)) (show 0 ≤ ∏ x ∈ A, factor x by linarith [aux A])
  have hhigh : (∏ x ∈ B, factor x) < 2 := by
    apply high
    · intro j
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _
        (show B ⊆ S from Finset.filter_subset _ _))) (pack j)
    · intro x hx
      exact le_of_not_gt (Finset.mem_filter.mp hx).2
  rw [← Finset.prod_filter_mul_prod_filter_not S P factor,← mul_assoc]
  have hp : 0 < (m:ℚ)*(∏ x ∈ A, factor x) :=
    mul_pos (by exact_mod_cast hm) (by linarith [aux A])
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hhigh hp) (by linarith)


theorem expansion (y : ℕ → ℕ) (k : ℕ) (odd : ∀ i < k, y i % 2 = 1)
    (step : ∀ i < k, y (i+1)=U (y i)) :
    (2:ℚ)^clock y k * y k = 3^k*y 0*(∏ i ∈ Finset.range k, factor (y i)) := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    have e : (2:ℚ)^v2 (3*y k+1)*y (k+1) = 3*(y k:ℚ)+1 := by
      rw [step k (by omega)]
      exact_mod_cast U_spec (y k)
    have f : (3:ℚ)*y k+1=3*y k*factor (y k) := by
      have p := odd k (by omega)
      have nz : (y k:ℚ) ≠ 0 := by exact_mod_cast (show y k ≠ 0 by omega)
      unfold factor cost
      field_simp
    rw [clock,pow_add,mul_assoc,e,f,Finset.prod_range_succ,pow_succ]
    have h := ih (fun i hi => odd i (by omega)) (fun i hi => step i (by omega))
    linear_combination (3*factor (y k))*h

theorem endpoint (y : ℕ → ℕ) (k : ℕ) (odd : ∀ i < k, y i % 2 = 1)
    (step : ∀ i < k, y (i+1)=U (y i))
    (inj : ∀ i < k, ∀ j < k, y i=y j → i=j)
    (pos : 0 < y 0) (low : ∀ i < k, y 0 ≤ y i) :
    2^clock y k * y k < 2 * 3^k * max (y 0) bound := by
  let S := (Finset.range k).image y
  have pack : ∀ j : ℕ, (S.filter (fun x => x < 32^j)).card ≤ 29^j + 2*27^j + 5*j := by
    intro n
    have ins : (S.filter (fun x => x < 32^n)) ⊆
        ((Finset.range k).filter (fun i => y i < 32^n)).image y := by
      intro x hx
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,b⟩,rfl⟩
    apply (Finset.card_le_card ins).trans
    apply Finset.card_image_le.trans
    cases k with
    | zero => simp
    | succ t =>
      exact packing_U y t n (fun i h => odd i (by omega)) (fun i h => step i (by omega))
        (fun i hi j hj => inj i (by omega) j (by omega))
  have l : ∀ x ∈ S, y 0 ≤ x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact low i (Finset.mem_range.mp hi)
  have a := product_bound (y 0) pos S pack l
  have ie : Set.InjOn y ↑(Finset.range k) :=
    fun i hi j hj => inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  unfold S at a
  rw [Finset.prod_image ie] at a
  have w := mul_lt_mul_of_pos_left a (show 0 < (3:ℚ)^k by positivity)
  rw [← mul_assoc, ← expansion y k odd step] at w
  have h : (2:ℚ)^clock y k * y k < 2 * 3^k * (max (y 0) bound:ℕ) := by linarith
  exact_mod_cast h

theorem bad_drop {v y : ℕ} (h : Bad (2^v*y)) : Bad y := by
  induction v with
  | zero => simpa using h
  | succ v ih =>
    rw [pow_succ',mul_assoc] at h
    have e : T (2*(2^v*y)) = 2^v*y := by unfold T;split <;>omega
    exact ih (e ▸ h.next : Bad (2^v*y))

theorem bad_u {x : ℕ} (b : Bad x) (o : x%2=1) : Bad (U x) := by
  have e := U_spec x
  obtain ⟨v,p⟩ := Nat.exists_eq_succ_of_ne_zero
    (show v2 (3*x+1) ≠ 0 by have := one_le_v2_of_odd o; omega)
  rw [p,pow_succ',mul_assoc] at e
  have t : T x = 2^v*U x := by unfold T;split <;>omega
  exact bad_drop (v:=v) (t ▸ b.next)

theorem bad_orig {a E : ℕ} (h : Bad (F E a)) : Bad a := by
  induction E generalizing a with
  | zero => exact h
  | succ E ih => exact Bad.prev (ih (a:=T a) h)

theorem base_growth (E x : ℕ) : 3^(odds E x)*x ≤ 2^E * F E x := by
  induction E with
  | zero => simp [F,odds]
  | succ E ih =>
    rw [odds,pow_add,pow_succ 2]
    have b : 3^(F E x%2)*F E x ≤ 2*F (E+1) x := by
      change _ ≤ 2*orbit T (E+1) x
      rw [orbit_succ']
      change _ ≤ 2*T (F E x)
      unfold T
      split
      · rename_i h; rw [h];norm_num;omega
      · rw [show F E x%2=1 by omega];norm_num;omega
    change 3^odds E x * 3^(F E x%2)*x ≤ _
    nlinarith only [Nat.mul_le_mul_left (3^(F E x%2)) ih, Nat.mul_le_mul_left (2^E) b]

theorem compare (y : ℕ → ℕ) (k : ℕ) (hm : LeastBad (y 0))
    (odd : ∀ i < k, y i % 2 = 1) (step : ∀ i < k, y (i+1)=U (y i))
    (inj : ∀ i < k, ∀ j < k, y i=y j → i=j)
    (a E : ℕ) (ha : F E a = y k) :
    2^clock y k * 3^(odds E a) * y 0 < 2 * 2^E * 3^k * max (y 0) bound := by
  have bad : ∀ i ≤ k, Bad (y i) := by
    intro i
    induction i with
    | zero => exact fun _ => hm.1
    | succ i ih =>
      intro p
      rw [step i (by omega)]
      exact bad_u (ih (by omega)) (odd i (by omega))
  have ep := endpoint y k odd step inj hm.1.1 (fun i h => hm.2 _ (bad i h.le))
  have az := hm.2 a (bad_orig (E:=E) (by rw [ha];exact bad k le_rfl))
  have low := (Nat.mul_le_mul_left (3^(odds E a)) az).trans (base_growth E a)
  rw [ha] at low
  nlinarith only [Nat.mul_le_mul_left (2^clock y k) low, Nat.mul_lt_mul_of_pos_left ep
    (show 0 < 2^E by positivity)]


theorem same_depth (y : ℕ → ℕ) (k : ℕ) (hm : LeastBad (y 0))
    (odd : ∀ i < k, y i % 2 = 1) (step : ∀ i < k, y (i+1)=U (y i))
    (inj : ∀ i < k, ∀ j < k, y i=y j → i=j)
    (a E : ℕ) (ha : F E a = y k) (hk : odds E a = k)
    (d : ℕ) (enough : bound ≤ 2^d*y 0) : clock y k ≤ E+d := by
  have h := compare y k hm odd step inj a E ha
  rw [hk] at h
  have b : max (y 0) bound ≤ 2^d*y 0 := by
    apply max_le _ enough
    simpa using Nat.mul_le_mul_right (y 0) (show 1 ≤ 2^d from Nat.one_le_pow _ _ (by decide))
  apply Nat.le_of_lt_succ
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  apply Nat.lt_of_mul_lt_mul_right (a:=3^k*y 0)
  rw [← mul_assoc, pow_succ 2 (E+d),pow_add 2 E]
  exact h.trans_le (by
    calc _ ≤ 2*2^E*3^k*(2^d*y 0) := Nat.mul_le_mul_left _ b
         _ = _ := by ring)

theorem optimal (y : ℕ → ℕ) (k : ℕ) (hm : LeastBad (y 0))
    (odd : ∀ i < k, y i % 2 = 1) (step : ∀ i < k, y (i+1)=U (y i))
    (inj : ∀ i < k, ∀ j < k, y i=y j → i=j)
    (a E : ℕ) (ha : F E a = y k) (hk : odds E a = k)
    (big : 2^330 ≤ y 0) : clock y k ≤ E :=
  same_depth y k hm odd step inj a E ha hk 0 (by rw [pow_zero,one_mul]; exact big)

theorem bounded_defect (y : ℕ → ℕ) (k : ℕ) (hm : LeastBad (y 0))
    (odd : ∀ i < k, y i % 2 = 1) (step : ∀ i < k, y (i+1)=U (y i))
    (inj : ∀ i < k, ∀ j < k, y i=y j → i=j)
    (a E : ℕ) (ha : F E a = y k) (hk : odds E a = k) :
    clock y k ≤ E+330 :=
  same_depth y k hm odd step inj a E ha hk 330 (by
    have p := Nat.mul_le_mul_left (2^330) (show 1 ≤ y 0 from hm.1.1)
    rw [mul_one] at p
    exact p)

/-- Temporary minimum does not imply exact optimality. -/
theorem local_failure :
    [0,1,2,3,4].map (fun t => orbit U t 79) = [79,119,179,269,101] ∧
    clock (fun t => orbit U t 79) 4 = 6 ∧
    F 5 39 = 101 ∧ odds 5 39 = 4 ∧ 5 < 6 := by decide +kernel

#print axioms harm
#print axioms product_bound
#print axioms endpoint
#print axioms compare
#print axioms same_depth
#print axioms optimal
#print axioms bounded_defect
#print axioms local_failure

end InverseOpt
