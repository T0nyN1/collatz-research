import Coverage.Words
namespace Coverage
open Finset Collatz InverseBudget
variable {y n : ℕ} {w : Word}

def cyl (n : ℕ) (w : Word) : Finset ℕ := (range (3^n)).filter (Legal w)

theorem ex_legal (w : Word) : ∃ a < 3^odd w, Legal w a := by
  by_cases h : odd w = 0
  · refine ⟨0,by simp [h],?_⟩
    simp [Legal,h,Nat.ModEq]; omega
  have hp : 1 < (3:ℕ)^odd w := one_lt_pow₀ (by decide) h
  have hc : Nat.Coprime (2^w.length) (3^odd w) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp
  have he : 2^w.length * u ≡ 1 [MOD 3^odd w] := by
    unfold Nat.ModEq; rw [hu,Nat.mod_eq_of_lt hp]
  refine ⟨(u*num w) % 3^odd w,Nat.mod_lt _ (by omega),?_⟩
  have hm : (u*num w) % 3^odd w ≡ u*num w [MOD 3^odd w] := by simp [Nat.ModEq]
  apply Nat.ModEq.trans (hm.mul_left _)
  simpa only [mul_assoc,one_mul] using he.mul_right (num w)

theorem card_cyl (hn : odd w ≤ n) : (cyl n w).card = 3^(n-odd w) := by
  obtain ⟨a,ha,hy⟩ := ex_legal w
  have hp : 0 < 3^odd w := by positivity
  have hpow : 3^n = 3^odd w * 3^(n-odd w) := by rw [← pow_add,Nat.add_sub_of_le hn]
  let f := fun i => 3^odd w * i + a
  have he : cyl n w = (range (3^(n-odd w))).image f := by
    ext y
    constructor
    · intro h
      obtain ⟨hr,hl⟩ := mem_filter.mp h
      rw [mem_range,hpow] at hr
      have hq : y / 3^odd w < 3^(n-odd w) := by
        rw [Nat.div_lt_iff_lt_mul hp,mul_comm]; exact hr
      refine mem_image.mpr ⟨_,mem_range.mpr hq,?_⟩
      have hmod : y % 3^odd w = a % 3^odd w := unique_class hl hy
      rw [Nat.mod_eq_of_lt ha] at hmod
      unfold f; rw [← hmod,Nat.div_add_mod]
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [mem_range] at hi
      refine mem_filter.mpr ⟨mem_range.mpr ?_, legal_congr hy (Nat.ModEq.modulus_mul_add.symm)⟩
      rw [hpow]
      have := Nat.mul_le_mul_left (3^odd w) hi
      change 3^odd w * (i+1) ≤ _ at this
      rw [mul_add,mul_one] at this
      unfold f; omega
  rw [he,card_image_of_injOn,card_range]
  intro i _ j _ hij
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel hij)

theorem odds_first (t x : ℕ) : odds (t+1) x = odds t (T x) + x%2 := by
  induction t with
  | zero => simp [odds]
  | succ t ih =>
    rw [odds,ih,orbit_succ]
    rw [odds]
    omega

/-- Every legal word at a positive target gives a genuine positive source. -/
theorem realize (hy : 0 < y) (hw : Legal w y) :
    ∃ x : ℕ, 0 < x ∧ 2^w.length*y = 3^odd w*x + num w ∧
      orbit T w.length x = y ∧ odds w.length x = odd w := by
  induction w with
  | nil => exact ⟨y,hy,by simp [num],rfl,rfl⟩
  | cons d w ih =>
    obtain ⟨x,hx,he,ht,ho⟩ := ih (legal_tail hw)
    cases d
    · have htx : T (2*x) = x := by simp [T]
      refine ⟨2*x,by omega,?_,?_,?_⟩
      · rw [List.length_cons,pow_succ',mul_assoc,he,odd_E,num_E]
        ring
      · rw [List.length_cons,orbit_succ,htx,ht]
      · rw [List.length_cons,odds_first,htx,ho,odd_E]; simp
    · unfold Legal at hw
      rw [List.length_cons,pow_succ',mul_assoc,he,odd_F,num_F,pow_succ] at hw
      have ha : 3^odd w * (2*x) ≡ 3^odd w * 1 [MOD 3^odd w * 3] := by
        apply Nat.ModEq.add_right_cancel' (2 * num w)
        convert hw using 1 <;> ring
      have hr : 2*x % 3 = 1 :=
        Nat.ModEq.mul_left_cancel' (by positivity : 3^odd w ≠ 0) ha
      let z := (2*x-1)/3
      have hz : 0 < z ∧ z % 2 = 1 ∧ 3*z + 1 = 2*x := by unfold z; omega
      have htz : T z = x := by unfold T; split <;> omega
      refine ⟨z,hz.1,?_,?_,?_⟩
      · rw [List.length_cons,pow_succ',mul_assoc,he,odd_F,num_F,pow_succ]
        calc
          _ = 3^odd w * (2*x) + 2*num w := by ring
          _ = _ := by rw [← hz.2.2]; ring
      · rw [List.length_cons,orbit_succ,htz,ht]
      · rw [List.length_cons,odds_first,htz,ho,odd_F,hz.2.1]

end Coverage
