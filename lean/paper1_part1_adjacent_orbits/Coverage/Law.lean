import Coverage.Cylinder
import Coverage.Packing
namespace Coverage
open Finset

def covered (B : ℚ) (j n : ℕ) : Finset ℕ := (leaves B j n []).biUnion (cyl n)

variable {s : Finset Word} {j n : ℕ} {B : ℚ}

theorem cyl_scale {w : Word} (hn : odd w ≤ n) :
    ((cyl n w).card : ℚ) * 3 ^ odd w = 3 ^ n := by
  rw [card_cyl hn]; push_cast; rw [← pow_add,Nat.sub_add_cancel hn]

theorem leaf_budget {w : Word} (h : w ∈ leaves B j n []) : odd w ≤ n := by
  simpa using (leaf_info h).2.2.1

theorem leaf_good {w : Word} (h : w ∈ good B j n) : w ∈ leaves B j n [] :=
  (mem_filter.mp h).1

/-- Remove one maximal ternary cylinder at a time. The estimate is also valid
    for an arbitrary subset of the retained successful leaves. -/
theorem charge (pack : type_of% @packing) (hB : 1 ≤ B) (hs : s ⊆ good B j n) :
    (∑ w ∈ s, mass w) * 3^n ≤ (33/2) * B^2 * (s.biUnion (cyl n)).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp hne]
    obtain ⟨u,hu,hmin⟩ := exists_min_image s odd hne
    obtain ⟨y,_,hy⟩ := ex_legal u
    have hod := leaf_budget (leaf_good (hs hu))
    let p := fun w : Word => Legal (cut (odd u) w) y
    have hpu : p u := legal_mono (cut_spec _ u le_rfl).1 hy
    let d := s.filter (fun w => ¬p w)
    have hd : d ⊂ s := filter_ssubset.mpr ⟨u,hu,not_not.mpr hpu⟩
    have hr := ih d hd (Subset.trans hd.1 hs)
    have hdis : Disjoint (cyl n u) (d.biUnion (cyl n)) := by
      rw [Finset.disjoint_left]
      intro z hz hzd
      obtain ⟨v,hv,hzv⟩ := mem_biUnion.mp hzd
      obtain ⟨hvs,hp⟩ := mem_filter.mp hv
      obtain ⟨hcut,ho⟩ := cut_spec _ v (hmin v hvs)
      apply hp
      have hl : Legal u z := (mem_filter.mp hz).2
      have hly : Legal v z := (mem_filter.mp hzv).2
      exact legal_congr (legal_mono hcut hly) (by rw [ho]; exact unique_class hl hy)
    have hcard : (cyl n u).card + (d.biUnion (cyl n)).card ≤ (s.biUnion (cyl n)).card := by
      rw [← card_union_of_disjoint hdis]
      apply card_le_card
      intro z hz
      rcases mem_union.mp hz with h | h
      · exact mem_biUnion.mpr ⟨_,hu,h⟩
      · obtain ⟨v,hv,hzv⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨v,hd.1 hv,hzv⟩
    have hc : (∑ v ∈ s.filter p, mass v) * 3^n ≤ (33/2)*B^2 * (cyl n u).card := by
      have hc := pack (r:=odd u) (y:=y) hB (Subset.trans (filter_subset p s) hs)
        (fun v hv => ⟨hmin v (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
      rw [← cyl_scale hod]
      calc
        _ = ((∑ v ∈ s.filter p, mass v) * 3^odd u) * (cyl n u).card := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    rw [← sum_filter_add_sum_filter_not s p mass,add_mul]
    refine (add_le_add hc hr).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

/-- Upper union bound. No disjointness of legal cylinders is assumed. -/
theorem union_upper (hB : 1 ≤ B) (j n : ℕ) :
    B^2 * (covered B j n).card ≤ prob B j n 1 * 3^n := by
  have ht : (∑ w ∈ leaves B j n [], mass w) = prob B j n 1 := by simp [sum_mass]
  rw [← ht]
  have hc : ((covered B j n).card : ℚ) ≤ ∑ w ∈ leaves B j n [], ((cyl n w).card : ℚ) := by
    exact_mod_cast (card_biUnion_le (s:=leaves B j n []) (t:=cyl n))
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg B)).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum ?_
  intro w hw
  have hg := (leaf_info hw).2.1
  calc
    _ ≤ gain w ^ 2 * (cyl n w).card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hg.le 2) (by positivity)
    _ = mass w * 3 ^ n := by
      rw [mass, ← cyl_scale (leaf_budget hw)]
      field_simp

theorem law_of (moment : type_of% @half_good) (pack : type_of% @packing) :
    ∀ {B : ℚ}, 1 ≤ B → ∀ j n : ℕ,
      B^2 * (covered B j n).card ≤ prob B j n 1 * 3^n ∧
      prob B j n 1 * 3^n ≤ 33 * B^2 * (covered B j n).card := by
  intro B hB j n
  refine ⟨union_upper hB j n,?_⟩
  have hl := charge pack hB (s:=good B j n) (by rfl)
  have hc : ((good B j n).biUnion (cyl n)).card ≤ (covered B j n).card := by
    apply card_le_card
    intro z hz
    obtain ⟨v,hv,hy⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨v,leaf_good hv,hy⟩
  have hq : (((good B j n).biUnion (cyl n)).card : ℚ) ≤ (covered B j n).card := by
    exact_mod_cast hc
  have hu := hl.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  linarith only [hu,mul_le_mul_of_nonneg_right (moment hB j n) (by positivity : 0 ≤ (3:ℚ)^n)]

theorem law {B : ℚ} (hB : 1 ≤ B) (j n : ℕ) :
    B^2 * (covered B j n).card ≤ prob B j n 1 * 3^n ∧
    prob B j n 1 * 3^n ≤ 33 * B^2 * (covered B j n).card :=
  law_of half_good packing hB j n

end Coverage
