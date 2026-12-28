import Coverage.FourthDigits
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Finset

def idx (p q t j : ℕ) := (range t).filter (fun i => sidBack p q (i+1) < j)

def width (q : ℕ) (y : ℕ → ℤ) := (diff q y (q-1)).toNat

def offset (q j : ℕ) (y : ℕ → ℤ) :=
  (diff q y (q-1-j)-diff q y (q-1)).toNat

def label (p q t j : ℕ) (y : ℕ → ℤ) :=
  (idx p q t j).card + offset q j y / 3^t

theorem idx_mono {p q t i j : ℕ} (h : i ≤ j) : idx p q t i ⊆ idx p q t j := by
  intro k hk
  simp only [idx,mem_filter] at hk ⊢
  exact ⟨hk.1,hk.2.trans_le h⟩

theorem offset_bounds {p q j : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) (hj : j < q) :
    (offset q j y:ℤ) = diff q y (q-1-j)-diff q y (q-1) ∧ offset q j y ≤ width q y := by
  have hq := b.band.size
  have h := curve_strict b
  have := diff_decr h (show q-1-j ≤ q-1 by omega) (by omega)
  have := diff_decr h (show 0 ≤ q-1-j by omega) (by omega)
  have := diff_end (by omega : 2 ≤ q) (h 0 (by omega))
  unfold offset width
  omega

theorem offset_order {p q i j : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (he : i < j) (hj : j < q) : offset q i y < offset q j y := by
  have := (offset_bounds b hj).1
  have := (offset_bounds b (he.trans hj)).1
  have := diff_decr (curve_strict b) (show q-1-j ≤ q-1-i by omega) (by omega)
  omega

theorem label_lt {p q t j : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) (hj : j < q) :
    label p q t j y < t+1+width q y/3^t := by
  have hi : (idx p q t j).card ≤ t :=
    (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  have hd : offset q j y / 3^t ≤ width q y / 3^t := Nat.div_le_div_right (offset_bounds b hj).2
  unfold label
  omega

theorem subcol_scale {q j r : ℕ} {a : ℕ → ℤ} (h : r ≠ j) :
    subcol q j a r = (if r < j then 2 else 1)*raw q j a r := by
  unfold subcol arcShift arcSc raw
  split_ifs <;> omega

theorem equal_digits {p q i j t : ℕ} {a : ℕ → ℤ}
    (hi : i ∈ room p q t) (hj : j ∈ room p q t)
    (he : idx p q t i = idx p q t j)
    (hw : encode t (letter p q i a) = encode t (letter p q j a)) :
    ∀ r < t, subcol q i a (sidBack p q (r+1)) = subcol q j a (sidBack p q (r+1)) := by
  intro r hr
  have ht : sidBack p q (r+1) < i ↔ sidBack p q (r+1) < j := by
    have h : r ∈ idx p q t i ↔ r ∈ idx p q t j := by rw [he]
    simpa only [idx,mem_filter,mem_range,hr,true_and] using h
  have hh := word_eq hw r hr
  unfold letter at hh
  rw [subcol_scale ((room_ok hi).2 _ (by omega)),subcol_scale ((room_ok hj).2 _ (by omega)),
    hh,if_congr ht rfl rfl]

theorem subcol_end {q j : ℕ} {y : ℕ → ℤ} (hj : j < q) :
    subcol q j y (q-1) = diff q y (q-1-j) := by
  have he : q-1-(j+1) = q-1-j-1 := by omega
  by_cases h : j = q-1
  · subst j
    simp only [subcol,arcShift,arcSc,arcAt,diff,Nat.sub_self,ite_eq_left (by omega : q-1 ≤ q-1),
      ite_eq_right (by omega : ¬ q-1+1 ≤ q-1),ite_eq_right (by decide : ¬ 1 ≤ 0),
      show q+(q-1)-(q-1+1)=q-1 by omega,one_mul,Nat.add_zero]
  simp only [subcol,arcShift,arcSc,arcAt,diff,ite_eq_left (by omega : j+1 ≤ q-1),
    ite_eq_left (by omega : j ≤ q-1),ite_eq_left (by omega : 1 ≤ q-1-j),he,one_mul]

theorem offset_dvd {p q i j t : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hi : i ∈ room p q t) (hj : j ∈ room p q t)
    (he : idx p q t i = idx p q t j)
    (hw : encode t (letter p q i a) = encode t (letter p q j a)) :
    (3:ℤ)^t ∣ (offset q j y:ℤ)-offset q i y := by
  have hu := (room_ok hi).1
  have hv := (room_ok hj).1
  let F := fun (z : ℕ → ℤ) r => subcol q j z r-subcol q i z r
  have hh : ArcRule p q (F y) (F a) := by
    intro r hr
    have hs (k : ℕ) (hk : k ≤ q) := arc_shift b.band hk b.data.rule r hr
    simp only [F,subcol,mul_sub,hs _ hu.le,hs _ hv.le,hs (i+1) (by omega),hs (j+1) (by omega)]
    ring
  have hd := sid_div b.band hh t 0 (by
    intro r hr
    rw [Nat.zero_add]
    exact sub_eq_zero.mpr (equal_digits hi hj he hw r hr).symm)
  change (3:ℤ)^t ∣ subcol q j y (q-1)-subcol q i y (q-1) at hd
  rw [subcol_end hu,subcol_end hv] at hd
  rwa [(offset_bounds b hv).1,(offset_bounds b hu).1,sub_sub_sub_cancel_right]

end Coverage.CoprimeAttack.Fourth
