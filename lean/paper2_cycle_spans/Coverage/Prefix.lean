import Coverage.Tree
namespace Coverage
open Finset
variable {B : ℚ} {j n : ℕ} {w v p : Word} {s : Finset Word}

theorem mass_mono (h : p <:+ w) : mass w ≤ mass p := by
  obtain ⟨u,rfl⟩ := h
  induction u with
  | nil => simp
  | cons b u ih =>
    have := mp (u ++ p)
    cases b <;> simp <;> linarith

theorem kraft (hs : s ⊆ leaves B j n w) (hp : ∀ v ∈ s, p <:+ v) :
    ∑ v ∈ s, mass v ≤ mass p := by
  induction j generalizing n w with
  | _ =>
    by_cases hne : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; exact mp _
    obtain ⟨v,hv⟩ := hne
    have hw := (leaf_info (hs hv)).1
    by_cases hl : p.length ≤ w.length
    · exact (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => mp x)).trans
        ((sum_le_mass _ _ _ _).trans (mass_mono (common (hp v hv) hw hl)))
    have bad : v ≠ w := by
      intro h
      have := (hp v hv).length_le
      rw [h] at this; omega
    first
    | rw [leaves] at hs
      split at hs
      · exact (bad (mem_singleton.mp (hs hv))).elim
      · exact (notMem_empty _ (hs hv)).elim
    | rename_i j ih
      cases n with
      | zero =>
        rw [leaves] at hs
        split at hs
        · exact (bad (mem_singleton.mp (hs hv))).elim
        · exact (notMem_empty _ (hs hv)).elim
      | succ n =>
        rw [leaves] at hs
        split at hs
        · exact (bad (mem_singleton.mp (hs hv))).elim
        · have unique (d e : Bool) (a b : Word) (ha : a ∈ s) (hb : b ∈ s)
              (had : d::w <:+ a) (hbe : e::w <:+ b) : d = e := by
            have hd := common had (hp a ha) (by simp; omega)
            have he := common hbe (hp b hb) (by simp; omega)
            have hde := common hd he (by simp)
            simpa using hde.eq_of_length (by simp)
          rcases mem_union.mp (hs hv) with he | hf
          · apply ih (n:=n+1) (w:=false::w)
            intro b hb
            rcases mem_union.mp (hs hb) with h | h
            · exact h
            · have := unique false true v b hv hb (leaf_info he).1 (leaf_info h).1
              contradiction
          · apply ih (n:=n) (w:=true::w)
            intro b hb
            rcases mem_union.mp (hs hb) with h | h
            · have := unique true false v b hv hb (leaf_info hf).1 (leaf_info h).1
              contradiction
            · exact h

/-- Stop as soon as the r-th F has been read. -/
def cut (r : ℕ) : Word → Word
  | [] => []
  | d :: w => if r ≤ odd w then cut r w else d::w

theorem cut_spec (r : ℕ) (w : Word) (h : r ≤ odd w) :
    cut r w <:+ w ∧ odd (cut r w) = r := by
  induction w with
  | nil => simp at h; simp [cut,h]
  | cons d w ih =>
    rw [cut]
    split
    · rename_i he
      exact ⟨(ih he).1.trans (List.suffix_cons _ _),(ih he).2⟩
    · exact ⟨List.suffix_refl _,by cases d <;> simp at * <;> omega⟩

theorem to_prefix (hs : s ⊆ leaves B j n w) (r : ℕ) (hr : ∀ v ∈ s, r ≤ odd v) :
    ∑ v ∈ s, mass v ≤ ∑ p ∈ s.image (cut r), mass p := by
  rw [← sum_fiberwise_of_maps_to (g:=cut r) (fun v hv => mem_image_of_mem _ hv) mass]
  refine sum_le_sum ?_
  intro p _
  apply kraft (Subset.trans (filter_subset _ _) hs)
  intro v hv
  obtain ⟨h,hp⟩ := mem_filter.mp hv
  rw [← hp]
  exact (cut_spec r v (hr v h)).1

end Coverage
