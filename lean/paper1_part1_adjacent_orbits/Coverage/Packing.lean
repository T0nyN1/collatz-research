import Coverage.Prefix
namespace Coverage
open Finset

variable {s : Finset Word} {r t y j n : ℕ} {B K : ℚ}

theorem spacing (hk : 0 ≤ K)
    (hs : ∀ w ∈ s, odd w = r ∧ w.length = t ∧ Legal w y ∧ offset w ≤ K) :
    (s.card : ℚ) ≤ K / G r t + 1 := by
  let q := fun w => num w / 3^r
  have hg := G_pos r t
  have hc : s.card ≤ ⌊K / G r t⌋₊ + 1 := by
    conv_rhs => rw [← card_range (⌊K / G r t⌋₊ + 1)]
    apply card_le_card_of_injOn q
    · intro w hw
      obtain ⟨ho,hl,_,hb⟩ := hs w hw
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      apply (le_div_iff₀ hg).mpr
      refine le_trans ?_ hb
      rw [offset,hl,G,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.div_mul_le_self (num w) (3^r)
    · intro a ha b hb hq
      obtain ⟨hoa,hla,hya,_⟩ := hs a ha
      obtain ⟨hob,hlb,hyb,_⟩ := hs b hb
      unfold Legal at hya hyb
      rw [hoa,hla] at hya
      rw [hob,hlb] at hyb
      have hr : num a % 3^r = num b % 3^r := hya.symm.trans hyb
      apply num_inj (hla.trans hlb.symm) (hoa.trans hob.symm)
      unfold q at hq
      calc
        _ = _ := (Nat.div_add_mod (num a) (3^r)).symm
        _ = _ := by rw [hr,hq,Nat.div_add_mod]
  exact (show (s.card : ℚ) ≤ (⌊K / G r t⌋₊ : ℚ)+1 by exact_mod_cast hc).trans
    (add_le_add_left (Nat.floor_le (div_nonneg hk hg.le)) _)

theorem layer (hk : 0 ≤ K)
    (hs : ∀ w ∈ s, odd w = r ∧ w.length = t ∧ Legal w y ∧ offset w ≤ K) :
    (∑ w ∈ s, mass w) * 3^r ≤ G r t ^ 2 + K * G r t := by
  have h : ∑ w ∈ s, mass w = ∑ _w ∈ s, G r t ^ 2 / 3 ^ r := by
    refine sum_congr rfl ?_
    intro w hw
    obtain ⟨ho,ht,_,_⟩ := hs w hw
    rw [mass,gain,ho,ht]
  rw [h,sum_const,nsmul_eq_mul]
  have hg := G_pos r t
  have := mul_le_mul_of_nonneg_right (spacing hk hs) (sq_nonneg (G r t))
  calc
    _ = (s.card : ℚ) * G r t ^ 2 := by field_simp
    _ ≤ _ := this
    _ = _ := by field_simp; ring

/-- The previous bound sums geometrically over all lengths, with no factor j. -/
theorem layers (hk : 0 ≤ K)
    (hs : ∀ w ∈ s, odd w = r ∧ t ≤ w.length ∧ Legal w y ∧ offset w ≤ K) :
    (∑ w ∈ s, mass w) * 3^r ≤ (4/3) * G r t ^ 2 + 2 * K * G r t := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hne : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, zero_mul]
      have := G_pos r t; positivity
    obtain ⟨v,hv,hmin⟩ := exists_min_image s List.length hne
    have h1 : (∑ w ∈ s with w.length = v.length, mass w) * 3^r ≤
        G r v.length ^ 2 + K * G r v.length := by
      apply layer (y:=y) hk
      intro w hw
      obtain ⟨hw,hl⟩ := mem_filter.mp hw
      obtain ⟨ho,_,hy,hk'⟩ := hs w hw
      exact ⟨ho,hl,hy,hk'⟩
    have h2 : (∑ w ∈ s with ¬ w.length = v.length, mass w) * 3^r ≤
        (4/3) * G r (v.length+1) ^ 2 + 2 * K * G r (v.length+1) := by
        apply ih _ (filter_ssubset.mpr ⟨v,hv,by simp⟩)
        intro w hw
        obtain ⟨hw,hl⟩ := mem_filter.mp hw
        obtain ⟨ho,_,hy,hk'⟩ := hs w hw
        exact ⟨ho,by have := hmin w hw; omega,hy,hk'⟩
    rw [G_step] at h2
    have hgt : G r v.length ≤ G r t := by
      unfold G
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (hs v hv).2.1)
    rw [← sum_filter_add_sum_filter_not s (fun w => w.length = v.length) mass,add_mul]
    have hsq := pow_le_pow_left₀ (G_pos r v.length).le hgt 2
    linarith only [h1,h2,hsq,mul_le_mul_of_nonneg_left hgt hk]

theorem packing (hB : 1 ≤ B) (hs : s ⊆ good B j n)
    (hr : ∀ w ∈ s, r ≤ odd w ∧ Legal (cut r w) y) :
    (∑ w ∈ s, mass w) * 3^r ≤ (33/2) * B ^ 2 := by
  have hs' : s ⊆ leaves B j n [] := hs.trans (filter_subset _ _)
  have hpre := to_prefix hs' r (fun w hw => (hr w hw).1)
  let a := s.image (cut r)
  have spec : ∀ p ∈ a, odd p = r ∧ Legal p y ∧
      offset p ≤ 9*B/2 ∧ G r p.length ≤ 3*B/2 := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    obtain ⟨ho,hy⟩ := hr w hw
    obtain ⟨h,hc⟩ := cut_spec r w ho
    obtain ⟨hL,hb⟩ := mem_filter.mp (hs hw)
    exact ⟨hc,hy,(offset_mono h).trans hb,by simpa only [gain,hc] using path_cap hB hL h⟩
  refine (mul_le_mul_of_nonneg_right hpre (by positivity : 0 ≤ (3:ℚ)^r)).trans ?_
  change (∑ p ∈ a, mass p) * 3^r ≤ _
  by_cases he : a.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp he, sum_empty, zero_mul]; positivity
  obtain ⟨v,hv,hmin⟩ := exists_min_image a List.length he
  have hk : 0 ≤ 9*B/2 := by linarith
  refine (layers (s:=a) (t:=v.length) (y:=y) hk ?_).trans ?_
  · intro p hp
    obtain ⟨ho,hy,hb,_⟩ := spec p hp
    exact ⟨ho,hmin p hp,hy,hb⟩
  · have h := (spec v hv).2.2.2
    linarith only [pow_le_pow_left₀ (G_pos r v.length).le h 2,
      mul_le_mul_of_nonneg_left h hk]
end Coverage
