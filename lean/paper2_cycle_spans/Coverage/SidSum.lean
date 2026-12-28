import Coverage.SidColumn
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem sid_sign {p q r s : ℕ} {u v : ℕ → ℤ} (b : ArcBand p q) (h : ArcRule p q u v)
    (hb : ∀ i < q, -2 ≤ v i ∧ v i ≤ 2) (hr : r < q) (hs : s < q) (hu : 0 < u r) :
    0 < u s := by
  obtain ⟨n,_,hn⟩ := b.reach r hr s hs
  have hm (i : ℕ) : (arcJump p q)^[i] r < q ∧ 0 < u ((arcJump p q)^[i] r) := by
    induction i with
    | zero => exact ⟨hr,hu⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨arc_lt b ih.1,?_⟩
      have he := h _ ih.1
      have ha := hb _ ih.1
      unfold arcFac at he
      split at he <;> omega
  simpa only [hn] using (hm n).2

theorem sid_signal {p q r : ℕ} {u v : ℕ → ℤ} (b : ArcBand p q) (h : ArcRule p q u v)
    (hb : ∀ i < q, -2 ≤ v i ∧ v i ≤ 2) (hr : r < q) (hu : u r = 0) :
    ∀ i < q, v i = 0 := by
  have hz (s) (hs : s < q) : u s = 0 := by
    rcases lt_trichotomy 0 (u s) with h₁|h₁|h₁
    · exact False.elim ((sid_sign b h hb hs hr h₁).ne hu.symm)
    · exact h₁.symm
    have hm : ArcRule p q (fun i => -u i) (fun i => -v i) := by
      intro i hi
      simp only [mul_neg,h i hi,neg_add]
    have hn := sid_sign b hm (fun i hi => by have := hb i hi; omega)
      hs hr (neg_pos.mpr h₁)
    omega
  intro i hi
  have he := h _ hi
  rw [hz i hi,hz _ (arc_lt b hi),mul_zero,mul_zero] at he
  omega

theorem sid_sorted (C : type_of% @sid_column) {p q k i j m n : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q)
    (d : SidData p q k y a) (hk : k ≤ q) (hi : i < k) (hj : j < k)
    (hm : m < k) (hn : n < k) (h₁ : i ≤ j) (h₂ : m ≤ n)
    (eq : ∀ r < q, arcShift q i a r + arcShift q j a r =
      arcShift q m a r + arcShift q n a r) : i=m ∧ j=n := by
  have h : i=m := by
    rcases lt_trichotomy i m with li|ei|gi
    · have t := eq i (by omega)
      rw [sid_col_same d,sid_col_base d hk hm li,sid_col_base d hk hn (li.trans_le h₂)] at t
      have e := ((C b d hk hj).bit i (by omega)).2.1
      omega
    · exact ei
    have t := eq m (by omega)
    rw [sid_col_same d,sid_col_base d hk hi gi,sid_col_base d hk hj (gi.trans_le h₁)] at t
    have e := ((C b d hk hn).bit m (by omega)).2.1
    omega
  subst m
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy j n with lj|ej|gj
  · have t := add_left_cancel (eq j (by omega))
    rw [sid_col_same d,sid_col_base d hk hn lj] at t
    omega
  · exact ej
  have t := add_left_cancel (eq n (by omega))
  rw [sid_col_same d,sid_col_base d hk hj gj] at t
  omega

theorem sid_sum_of (C : type_of% @sid_column)
    {p q k i j m n r : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : SidData p q k y a)
    (hk : k ≤ q) (hi : i < k) (hj : j < k) (hm : m < k) (hn : n < k) (hr : r < q)
    (he : arcShift q i y r + arcShift q j y r = arcShift q m y r + arcShift q n y r) :
    i=m ∧ j=n ∨ i=n ∧ j=m := by
  let u := fun (f : ℕ → ℤ) (s : ℕ) =>
    (arcShift q i f s + arcShift q j f s)-(arcShift q m f s + arcShift q n f s)
  have h : ArcRule p q (u y) (u a) := by
    intro s hs
    simp only [u,mul_sub,mul_add,(C b d hk hi).rule s hs,(C b d hk hj).rule s hs,
      (C b d hk hm).rule s hs,(C b d hk hn).rule s hs]
    ring
  have hl (s) (hs : s < q) : -2 ≤ u a s ∧ u a s ≤ 2 := by
    have h₁ := (C b d hk hi).bit _ hs
    have h₂ := (C b d hk hj).bit _ hs
    have h₃ := (C b d hk hm).bit _ hs
    have h₄ := (C b d hk hn).bit _ hs
    dsimp [u]
    omega
  have h₁ := sid_signal b h hl hr (sub_eq_zero.mpr he)
  have eq (s) (hs : s<q) := sub_eq_zero.mp (h₁ s hs)
  rcases le_total i j with lij|lji <;> rcases le_total m n with lmn|lnm
  · exact Or.inl (sid_sorted C b d hk hi hj hm hn lij lmn eq)
  · exact Or.inr (sid_sorted C b d hk hi hj hn hm lij lnm (fun s hs => (eq s hs).trans (add_comm _ _)))
  · exact Or.inr (sid_sorted C b d hk hj hi hm hn lji lmn (fun s hs => (add_comm _ _).trans (eq s hs))).symm
  exact Or.inl (sid_sorted C b d hk hj hi hn hm lji lnm (fun s hs =>
      (add_comm _ _).trans ((eq s hs).trans (add_comm _ _)))).symm

theorem sid_sum {p q k i j m n r : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : SidData p q k y a)
    (hk : k ≤ q) (hi : i < k) (hj : j < k) (hm : m < k) (hn : n < k) (hr : r < q)
    (he : arcShift q i y r + arcShift q j y r = arcShift q m y r + arcShift q n y r) :
    i=m ∧ j=n ∨ i=n ∧ j=m :=
  sid_sum_of sid_column b d hk hi hj hm hn hr he
end
end Coverage.Direct
