import Coverage.UnionBound
namespace Coverage.Guard
open Collatz InverseBudget InverseOpt FirstMerge Finset

def rich (b : ℕ) :=
  (range (32^b)).filter fun x => 108^b ≤ InverseOpt.wt (5*b) x

theorem rich_count (b : ℕ) : (rich b).card ≤ 29^b := by
  have hw : (rich b).card * 108^b ≤ ∑ x ∈ rich b, InverseOpt.wt (5*b) x := by
    simpa using sum_le_sum (s:=rich b) (f:=fun _ => 108^b) (g:=InverseOpt.wt (5*b))
      (fun _ h => (mem_filter.mp h).2)
  have hr : rich b ⊆ range (2^(5*b)) := by
    rw [pow_mul]; exact filter_subset _ _
  have ht := sum_le_sum_of_subset_of_nonneg (f:=InverseOpt.wt (5*b)) hr (fun _ _ _ => Nat.zero_le _)
  rw [InverseOpt.total] at ht
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 108^b by positivity)
  refine (hw.trans ht).trans ?_
  rw [← mul_pow,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem rich_of_delay {b x : ℕ} (h : 32^b ≤ x) (he : x ≤ F (5*b) x) :
    x % 32^b ∈ rich b := by
  have h1 := InverseOpt.growth (5*b) x
  rw [pow_mul 2] at h1
  change 32^b * F (5*b) x ≤ 3^odds (5*b) x * (x+32^b) at h1
  have hr : 3*b ≤ odds (5*b) x := by
    by_contra! hf
    have hl : 2*3^odds (5*b) x < 32^b := calc
      _ < 3^(odds (5*b) x + 1) := by rw [pow_succ]; have : 0 < 3^odds (5*b) x := (by positivity); omega
      _ ≤ 3^(3*b) := Nat.pow_le_pow_right (by decide) hf
      _ ≤ 32^b := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have hx : 0<x := lt_of_lt_of_le (by positivity) h
    have h2 := Nat.mul_lt_mul_of_pos_right hl hx
    have h3 := Nat.mul_le_mul_left (3^odds (5*b) x) h
    nlinarith only [h1,h2,h3,Nat.mul_le_mul_left (32^b) he]
  have hh := (InverseOpt.shift (5*b) (x % 32^b) (x / 32^b)).2
  rw [pow_mul 2] at hh
  change InverseOpt.wt (5*b) (x % 32^b + 32^b * (x / 32^b)) = _ at hh
  rw [Nat.mod_add_div] at hh
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),hh ▸ heavy hr⟩

def sources (b n : ℕ) :=
  (range (32^n)).filter (fun x => x ≤ F (5*b) x)

theorem source_count {b n : ℕ} (hbn : b≤n) (hb : 32^(2*b) ≤ 29^b*32^n) :
    32^b*(sources b n).card ≤ 2*29^b*32^n := by
  let A := (sources b n).filter (fun x => x<32^b)
  let B := (sources b n).filter (fun x => ¬x<32^b)
  have ha : A.card ≤ 32^b := (card_le_card (show A ⊆ range (32^b) from
      fun _ hx => mem_range.mpr (mem_filter.mp hx).2)).trans_eq (card_range _)
  have hb' : B.card ≤ (rich b ×ˢ range (32^(n-b))).card := by
    apply card_le_card_of_injOn (fun x => (x % 32^b,x / 32^b))
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hm,he⟩ := mem_filter.mp hx
      refine mem_product.mpr ⟨rich_of_delay (le_of_not_gt hx') he,mem_range.mpr ?_⟩
      rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,Nat.sub_add_cancel hbn]
      exact mem_range.mp hm
    intro x _ y _ h
    obtain ⟨hm,hd⟩ := Prod.mk.inj h
    calc
      x = _ := (Nat.mod_add_div x (32^b)).symm
      _ = y := by rw [hm,hd,Nat.mod_add_div]
  rw [card_product,card_range] at hb'
  have hc : A.card+B.card=(sources b n).card := card_filter_add_card_filter_not _
  have hA := Nat.mul_le_mul_left (32^b) ha
  rw [two_mul,pow_add] at hb
  have hB := Nat.mul_le_mul_left (32^b)
    (hb'.trans (Nat.mul_le_mul_right _ (rich_count b)))
  rw [mul_left_comm,←pow_add,Nat.add_sub_of_le hbn] at hB
  rw [←hc,mul_add,two_mul,add_mul]
  exact Nat.add_le_add (hA.trans hb) hB

theorem delays_of (U : type_of% @union_bound) :
    ∀ {S : Finset ℕ} {b n : ℕ}, b ≤ n → 32^(2*b) ≤ 29^b*32^n →
      (∀ x ∈ S, x<32^n ∧ ∃ a < 32^n, a ≤ F (5*b) a ∧ ∃ t, F t a=x) →
      32^b*S.card ≤ (3+10*n)*29^b*32^n := by
  intro S b n hbn hb h
  have hh := U (S:=S) (A:=sources b n) (n:=n) (fun _ hx => (h _ hx).1) (by
    intro x hx
    obtain ⟨_,a,ha,he,ht⟩ := h x hx
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,he⟩,ht⟩)
  have hp : 32^b*29^n ≤ 29^b*32^n := by
    conv_lhs => arg 2; rw [← Nat.add_sub_of_le hbn,pow_add]
    conv_rhs => arg 2; rw [← Nat.add_sub_of_le hbn,pow_add]
    rw [← mul_assoc,← mul_assoc,mul_comm (32^b)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have hq := Nat.mul_le_mul_left (32^b) (Nat.pow_le_pow_left (show 27≤29 by decide) n)
  have hc := Nat.mul_le_mul_left (5*n) (source_count hbn hb)
  linarith only [Nat.mul_le_mul_left (32^b) hh,hc,hp,hq]

theorem delays {S : Finset ℕ} {b n : ℕ} (hbn : b≤n) (hb : 32^(2*b) ≤ 29^b*32^n)
    (h : ∀ x ∈ S, x<32^n ∧ ∃ a < 32^n, a ≤ F (5*b) a ∧ ∃ t, F t a=x) :
    32^b*S.card ≤ (3+10*n)*29^b*32^n := delays_of union_bound hbn hb h
end Coverage.Guard
