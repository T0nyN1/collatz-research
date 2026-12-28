import Coverage.FourthLabel
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Finset

theorem no_same {p q i j t : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hi : i ∈ room p q t) (hj : j ∈ room p q t) (lt : i < j)
    (he : label p q t i y = label p q t j y)
    (hw : encode t (letter p q i a) = encode t (letter p q j a)) : False := by
  have ho := offset_order b lt (room_ok hj).1
  have hh : offset q i y/3^t ≤ offset q j y/3^t := Nat.div_le_div_right ho.le
  have hn : idx p q t i ⊆ idx p q t j := idx_mono lt.le
  have hc := card_le_card hn
  unfold label at he
  have hd := offset_dvd b hi hj (eq_of_subset_of_card_le hn (by omega)) hw
  have hg : 3^t ∣ offset q j y-offset q i y := by
    have hm : (3:ℤ)^t ∣ ((offset q j y-offset q i y : ℕ):ℤ) := by
      rwa [Nat.cast_sub ho.le]
    exact_mod_cast hm
  have hm := Nat.le_of_dvd (Nat.sub_pos_of_lt ho) hg
  have h1 := Nat.div_mul_le_self (offset q i y) (3^t)
  have h2 := Nat.lt_mul_div_succ (offset q j y) (by positivity : 0 < 3^t)
  rw [mul_comm (3^t),Nat.add_mul,one_mul,show offset q j y/3^t=offset q i y/3^t by omega] at h2
  omega

theorem room_card {p q t : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) :
    (room p q t).card ≤ (t+1+width q y/3^t)*pell t := by
  let key := fun j => (label p q t j y,encode t (letter p q j a))
  have hinj : Set.InjOn key ↑(room p q t) := by
    intro i hi j hj h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (no_same b hi hj lt h₁ h₂).elim
    · exact eq
    exact (no_same b hj hi gt h₁.symm h₂.symm).elim
  have hs : (room p q t).image key ⊆ range (t+1+width q y/3^t) ×ˢ words t := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (label_lt b (room_ok hj).1),allowed b hj⟩
  have hc := card_le_card hs
  rw [card_image_of_injOn hinj,card_product,card_range] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (word_card t))

theorem pell_bound {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) (t : ℕ) :
    q ≤ t+1 + (t+1+width q y/3^t)*pell t := by
  have h₁ := room_card (t:=t) b
  have h₂ : (blocked p q t).card ≤ t+1 := card_image_le.trans_eq (card_range _)
  have hs : range q ⊆ blocked p q t ∪ room p q t := by
    intro i hi
    by_cases h : i ∈ blocked p q t
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hc
  exact hc.trans (Nat.add_le_add h₂ h₁)

end Coverage.CoprimeAttack.Fourth
