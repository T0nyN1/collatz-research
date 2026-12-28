import Coverage.Law
namespace Coverage
open Finset Collatz InverseBudget

/-- The clock and the odd budget are simultaneous. -/
def Reached (m j n y : ℕ) : Prop :=
  ∃ x t : ℕ, 0 < x ∧ x < m ∧ t ≤ j ∧ odds t x ≤ n ∧ orbit T t x = y

def Window (m H j n : ℕ) (Y : Finset ℕ) : Prop :=
  Separate n Y ∧ ∀ y ∈ Y, H ≤ y ∧ y < H+3^n ∧ Reached m j n y

/-- The unique representative in the half-open interval starting at H. -/
def rep (H M a : ℕ) : ℕ := M * (H / M) + a + if a < H % M then M else 0

theorem rep_spec {a M : ℕ} (H : ℕ) (ha : a < M) :
    H ≤ rep H M a ∧ rep H M a < H+M ∧ rep H M a % M = a := by
  have hr := Nat.mod_lt H (by omega : 0 < M)
  have hd := Nat.div_add_mod H M
  unfold rep
  have h : (M * (H/M) + a) % M = a := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
  split <;> simp [Nat.add_mod_right,h] <;> omega

theorem lift_set {s : Finset ℕ} {m H j n : ℕ} (hs : s ⊆ range (3^n))
    (h : ∀ a ∈ s, ∀ y : ℕ, H ≤ y → y < H+3^n → y % 3^n = a → Reached m j n y) :
    ∃ Y, Window m H j n Y ∧ Y.card = s.card := by
  let f := rep H (3^n)
  have hspec (a : ℕ) (ha : a ∈ s) :
      H ≤ f a ∧ f a < H+3^n ∧ f a % 3^n = a :=
    rep_spec H (mem_range.mp (hs ha))
  refine ⟨s.image f,⟨?_,?_⟩,?_⟩
  · intro y hy z hz he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    unfold Nat.ModEq at he
    rw [(hspec a ha).2.2,(hspec b hb).2.2] at he
    rw [he]
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨hl,hu,hr⟩ := hspec a ha
    exact ⟨hl,hu,h a ha _ hl hu hr⟩
  · apply card_image_of_injOn
    intro a ha b hb he
    have hm := congrArg (fun y => y % 3^n) he
    exact (hspec a ha).2.2.symm.trans (hm.trans (hspec b hb).2.2)

theorem lift_of (real : type_of% @realize) :
    ∀ {B m H j n : ℕ}, 0 < H → (B*m ≥ H+3^n ∨ (H ≤ B*m ∧ 2^j * 3^n ≤ m)) →
      ∃ Y, Window m H j n Y ∧ Y.card = (covered B j n).card := by
  intro B m H j n hH hm
  apply lift_set
  · intro a ha
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hw).1
  intro a ha y hl hu he
  obtain ⟨w,hw,hwc⟩ := mem_biUnion.mp ha
  have hr := leaf_budget hw
  have htt : w.length ≤ j := by simpa using (leaf_info hw).2.2.2
  have hy : y ≡ a [MOD 3^n] := by
    unfold Nat.ModEq
    rw [he, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hwc).1)]
  have hleg := legal_congr (mem_filter.mp hwc).2 (hy.symm.of_dvd (pow_dvd_pow 3 hr))
  obtain ⟨x,hx,hxy,ht,ho⟩ := real (hH.trans_le hl) hleg
  refine ⟨x,w.length,hx,?_,htt,ho.trans_le hr,ht⟩
  have hg := (leaf_info hw).2.1
  rw [gain,G,lt_div_iff₀ (by positivity)] at hg
  have hg' : B * 2^w.length < 3^odd w := by exact_mod_cast hg
  have h2 : 2^w.length * y < 3^odd w * m := by
    rcases hm with hm | ⟨hm,hM⟩
    · calc
        _ < 2^w.length * (B*m) := Nat.mul_lt_mul_of_pos_left (hu.trans_le hm) (by positivity)
        _ = (B*2^w.length)*m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hg'.le
    · calc
        _ < 2^w.length * (B*m+3^n) :=
          Nat.mul_lt_mul_of_pos_left (hu.trans_le (Nat.add_le_add_right hm _)) (by positivity)
        _ = (B*2^w.length)*m + 2^w.length*3^n := by ring
        _ ≤ (B*2^w.length)*m + m :=
          Nat.add_le_add_left ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) htt)).trans hM) _
        _ = (B*2^w.length+1)*m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hg'
  rw [hxy] at h2
  exact Nat.lt_of_mul_lt_mul_left (by omega : 3^odd w * x < 3^odd w * m)

theorem lift {B m H j n : ℕ} (hH : 0 < H)
    (hm : B*m ≥ H+3^n ∨ (H ≤ B*m ∧ 2^j * 3^n ≤ m)) :
    ∃ Y, Window m H j n Y ∧ Y.card = (covered B j n).card :=
  lift_of realize hH hm
end Coverage
