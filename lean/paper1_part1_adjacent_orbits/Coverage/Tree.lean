import Coverage.Words

namespace Coverage
open Finset

/-- Remaining clock, remaining F budget, current gain. Strict crossing. -/
def prob (B : ℚ) : ℕ → ℕ → ℚ → ℚ
  | 0, _, g => if B < g then 1 else 0
  | _+1, 0, g => if B < g then 1 else 0
  | j+1, n+1, g => if B < g then 1 else
      prob B j (n+1) (g/2) / 4 + 3 * prob B j n (3*g/2) / 4

def leaves (B : ℚ) : ℕ → ℕ → Word → Finset Word
  | 0, _, w => if B < gain w then {w} else ∅
  | _+1, 0, w => if B < gain w then {w} else ∅
  | j+1, n+1, w => if B < gain w then {w} else
      leaves B j (n+1) (false::w) ∪ leaves B j n (true::w)

variable {B g : ℚ} {j n : ℕ} {w v : Word}

theorem prob_hit (h : B < g) : prob B j n g = 1 := by
  cases j <;> cases n <;> rw [prob, ite_eq_left h]

theorem prob_unit (B : ℚ) (j n : ℕ) (g : ℚ) :
    0 ≤ prob B j n g ∧ prob B j n g ≤ 1 := by
  induction j generalizing g n with
  | zero => rw [prob]; split <;> norm_num
  | succ j ih =>
    cases n with
    | zero => rw [prob]; split <;> norm_num
    | succ n =>
      rw [prob]; split
      · norm_num
      · have he := ih (n+1) (g/2)
        have hf := ih n (3*g/2)
        constructor <;> linarith

theorem prob_empty (h : g ≤ B) : prob B j 0 g = 0 := by
  cases j <;> rw [prob, ite_eq_right (not_lt.mpr h)]

/-- A factor three in gain compensates for losing one F opportunity. -/
theorem swap (hg : 0 < g) (j n : ℕ) :
    prob B j (n+1) g ≤ prob B j n (3*g) := by
  induction j generalizing n g with
  | zero =>
    rw [prob,prob]; split_ifs <;> linarith
  | succ j ih =>
    by_cases h : B < 3*g
    · rw [prob_hit h]; exact (prob_unit _ _ _ _).2
    have h' : ¬ B < g := by linarith
    cases n with
    | zero =>
      rw [prob_empty (le_of_not_gt h), prob, ite_eq_right h',
          prob_empty (by linarith : 3*g/2 ≤ B)]
      have he := ih (g:=g/2) (by positivity) 0
      rw [prob_empty (by linarith : 3*(g/2) ≤ B)] at he
      linarith
    | succ n =>
      rw [prob, ite_eq_right h', prob, ite_eq_right h]
      have he := ih (g:=g/2) (by positivity) (n+1)
      have hf := ih (g:=3*g/2) (by positivity) n
      rw [show 3*(g/2)=3*g/2 by ring] at he
      rw [show 3*(3*g/2)=3*(3*g)/2 by ring] at hf
      linarith

theorem leaf_hit (h : B < gain w) : leaves B j n w = {w} := by
  cases j <;> cases n <;> rw [leaves, ite_eq_left h]

theorem leaf_info (h : v ∈ leaves B j n w) :
    w <:+ v ∧ B < gain v ∧ odd v ≤ odd w + n ∧ v.length ≤ w.length + j := by
  induction j generalizing w n with
  | zero =>
    rw [leaves] at h
    split at h
    · simp only [mem_singleton] at h; subst v; simp_all
    · simp at h
  | succ j ih =>
    by_cases hw : B < gain w
    · rw [leaf_hit hw,mem_singleton] at h; subst v; simp_all
    cases n with
    | zero => rw [leaves, ite_eq_right hw] at h; simp at h
    | succ n =>
      rw [leaves, ite_eq_right hw,mem_union] at h
      rcases h with h | h
      · obtain ⟨hs,hg,ho,ht⟩ := ih h
        refine ⟨(List.suffix_cons _ _).trans hs,hg,?_,?_⟩ <;> simp_all <;> omega
      · obtain ⟨hs,hg,ho,ht⟩ := ih h
        refine ⟨(List.suffix_cons _ _).trans hs,hg,?_,?_⟩ <;> simp_all <;> omega

theorem common {a b x : Word} (ha : a <:+ x) (hb : b <:+ x)
    (hl : a.length ≤ b.length) : a <:+ b := by
  induction x with
  | nil => simp_all
  | cons d x ih =>
    rcases List.suffix_cons_iff.mp hb with rfl | hb
    · exact ha
    rcases List.suffix_cons_iff.mp ha with rfl | ha
    · have := hb.length_le; simp at hl; omega
    exact ih ha hb

theorem apart (B : ℚ) (j n : ℕ) (w : Word) :
    Disjoint (leaves B j (n+1) (false::w)) (leaves B j n (true::w)) := by
  rw [Finset.disjoint_left]
  intro v he hf
  have h := common (leaf_info he).1 (leaf_info hf).1 (by simp)
  have h' := h.eq_of_length (by simp)
  simp at h'

theorem sum_mass (B : ℚ) (j n : ℕ) (w : Word) :
    ∑ x ∈ leaves B j n w, mass x = mass w * prob B j n (gain w) := by
  induction j generalizing n w with
  | zero => rw [leaves,prob]; split <;> simp
  | succ j ih =>
    cases n with
    | zero => rw [leaves,prob]; split <;> simp
    | succ n =>
      rw [leaves,prob]; split
      · simp
      · rw [sum_union (apart _ _ _ _), ih,ih,me_step,mf_step,ge_step,gf_step]
        ring

theorem sum_le_mass (B : ℚ) (j n : ℕ) (w : Word) :
    ∑ v ∈ leaves B j n w, mass v ≤ mass w := by
  rw [sum_mass]
  exact mul_le_of_le_one_right (mp _) (prob_unit _ _ _ _).2

/-- The adjusted offset is a martingale before conditioning. -/
def adj (w : Word) : ℚ := offset w - 3 * gain w / 2

theorem stopped (B : ℚ) (j n : ℕ) (w : Word) :
    ∑ x ∈ leaves B j n w, adj x * mass x ≤
      adj w * (∑ x ∈ leaves B j n w, mass x) := by
  induction j generalizing n w with
  | zero => rw [leaves]; split <;> simp
  | succ j ih =>
    cases n with
    | zero => rw [leaves]; split <;> simp
    | succ n =>
      rw [leaves]; split
      · simp
      · rw [sum_union (apart _ _ _ _), sum_union (apart _ _ _ _)]
        refine (add_le_add (ih (n+1) (false::w)) (ih n (true::w))).trans ?_
        rw [sum_mass,sum_mass,me_step,mf_step,ge_step,gf_step]
        have hs := swap (B:=B) (g:=gain w/2) (half_pos (gp w)) j n
        rw [show 3*(gain w/2) = 3*gain w/2 by ring] at hs
        simp only [adj,be_step,bf_step,ge_step,gf_step]
        linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg (gp w).le (mp w))]

/-- Every prefix including the final one has gain at most 3B/2. -/
theorem path_cap (hB : 1 ≤ B) (h : v ∈ leaves B j n []) {a : Word}
    (ha : a <:+ v) : gain a ≤ 3*B/2 := by
  suffices aux : ∀ (i k : ℕ) (w : Word),
      (∀ u : Word, u <:+ w → gain u ≤ 3*B/2) →
      v ∈ leaves B i k w → gain a ≤ 3*B/2 by
    apply aux j n [] _ h
    intro u hu
    simp at hu
    subst u; rw [gain_nil]; linarith
  intro i
  induction i with
  | zero =>
    intro k w H hv
    rw [leaves] at hv
    split at hv
    · rw [mem_singleton] at hv; subst w; exact H a ha
    · simp at hv
  | succ i ih =>
    intro k w H hv
    by_cases hg : B < gain w
    · rw [leaf_hit hg,mem_singleton] at hv; subst w; exact H a ha
    cases k with
    | zero => simp [leaves,hg] at hv
    | succ k =>
      have step (d : Bool) : ∀ u : Word, u <:+ d::w → gain u ≤ 3*B/2 := by
        intro u hu
        rcases List.suffix_cons_iff.mp hu with rfl | hu
        · cases d <;> simp <;> linarith
        · exact H u hu
      rw [leaves,ite_eq_right hg,mem_union] at hv
      exact hv.elim (ih _ _ (step false)) (ih _ _ (step true))

def good (B : ℚ) (j n : ℕ) :=
  (leaves B j n []).filter (fun w => offset w ≤ 9*B/2)

theorem half_good (hB : 1 ≤ B) (j n : ℕ) :
    prob B j n 1 ≤ 2 * ∑ x ∈ good B j n, mass x := by
  have H := stopped B j n []
  let s := leaves B j n []
  have h0 : adj [] * (∑ x ∈ s, mass x) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg
    · norm_num [adj]
    · exact sum_nonneg (fun x _ => mp x)
  have hb : (9*B/2) * (∑ x ∈ s with ¬ offset x ≤ 9*B/2, mass x) ≤
      (∑ x ∈ s, adj x * mass x) + (9*B/4) * ∑ x ∈ s, mass x := by
    rw [mul_sum,mul_sum,← sum_add_distrib, sum_filter]
    apply sum_le_sum
    intro x hx
    have hg := path_cap hB hx (List.suffix_refl x)
    split <;> unfold adj <;> apply le_trans _ (le_of_eq
      (show (offset x - 3*gain x/2 + 9*B/4) * mass x =
        (offset x - 3*gain x/2)*mass x + 9*B/4*mass x by ring))
    · exact mul_le_mul_of_nonneg_right (by linarith) (mp x)
    · exact mul_nonneg (by linarith [op x]) (mp x)
  have he := sum_filter_add_sum_filter_not s (fun x => offset x ≤ 9*B/2) mass
  have hh : ∑ x ∈ s, mass x = prob B j n 1 := by simp [s,sum_mass]
  have hn : (∑ x ∈ s, adj x * mass x) ≤ 0 := H.trans h0
  rw [← hh]
  unfold good
  change (∑ x ∈ s, mass x) ≤ 2 * ∑ x ∈ s with offset x ≤ 9*B/2, mass x
  apply le_of_mul_le_mul_left _ (by linarith : 0 < B)
  linarith only [hb,hn,congrArg (fun t : ℚ => B*t) he]

end Coverage
