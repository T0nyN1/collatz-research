import Coverage.ValeCarry
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Nat Finset Coverage.Sep

theorem vale_div_of (K : type_of% @vale_carry) (m : ℕ) :
    lcmUpto (30*m) * (5*m+m).choose m ∣ multi (5*m) * lcmUpto (5*m) := by
  by_cases hz : m=0
  · subst m;norm_num [multi]
  let A := (15*m+15*m).choose (15*m)
  let B := (10*m+5*m).choose (5*m)
  let C := (5*m+m).choose m
  have ha : A ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hb : B ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hc : C ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hm : multi (5*m) = A*B := by
    unfold multi A B
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
  rw [hm]
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (lcmUpto_ne_zero _) hc)
    (mul_ne_zero (mul_ne_zero ha hb) (lcmUpto_ne_zero _))).mp
  intro p hp
  rw [factorization_mul (lcmUpto_ne_zero _) hc,
    factorization_mul (mul_ne_zero ha hb) (lcmUpto_ne_zero _),factorization_mul ha hb,
    Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
    factorization_lcmUpto _ hp,factorization_lcmUpto _ hp]
  let b := Nat.log p (30*m)+1
  have hA : Nat.log p (15*m+15*m) < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  have hB : Nat.log p (10*m+5*m) < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  have hC : Nat.log p (5*m+m) < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  unfold A B C
  rw [factorization_choose' hp hA,factorization_choose' hp hB,factorization_choose' hp hC]
  let U := (Ico 1 b).filter (fun i => p^i ≤ 15*m%p^i+15*m%p^i)
  let V := (Ico 1 b).filter (fun i => p^i ≤ 5*m%p^i+10*m%p^i)
  let W := (Ico 1 b).filter (fun i => p^i ≤ m%p^i+5*m%p^i)
  let I := Ico (Nat.log p (5*m)+1) b
  have hi {i} (h : i ∈ I) : i ∈ Ico 1 b ∧ 5*m < p^i ∧ p^i ≤ 30*m := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    exact ⟨mem_Ico.mpr ⟨by omega,hu⟩,
      (Nat.lt_pow_succ_log_self hp.one_lt _).trans_le (Nat.pow_le_pow_right hp.pos hl),
      (Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ hu)).trans
        (Nat.pow_log_le_self _ (by omega))⟩
  have hs : I ∪ W ⊆ U ∪ V := by
    intro i h
    rcases mem_union.mp h with h|h
    · obtain ⟨hg,hl,hu⟩ := hi h
      have hr := Sep.carry hl (hu.trans (by omega : 30*m ≤ 6*(5*m)))
      rw [←Nat.mul_assoc 3 5,←Nat.mul_assoc 2 5] at hr
      rcases hr with hr|hr
      · exact mem_union_left _ (mem_filter.mpr ⟨hg,hr⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hg,hr⟩)
    obtain ⟨hg,hk⟩ := mem_filter.mp h
    rcases (K (Nat.pow_pos hp.pos) hk).1 with hr|hr
    · exact mem_union_left _ (mem_filter.mpr ⟨hg,hr⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hg,hr⟩)
  have ht : I ∩ W ⊆ U ∩ V := by
    intro i h
    obtain ⟨he,hg⟩ := mem_inter.mp h
    obtain ⟨hg,hk⟩ := mem_filter.mp hg
    obtain ⟨h₁,h₂⟩ := (K (Nat.pow_pos hp.pos) hk).2 (hi he).2.1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hg,h₁⟩,mem_filter.mpr ⟨hg,h₂⟩⟩
  have hv := Nat.add_le_add (card_le_card hs) (card_le_card ht)
  rw [card_union_add_card_inter,card_union_add_card_inter] at hv
  unfold I b at hv
  rw [Nat.card_Ico] at hv
  change Nat.log p (30*m)+W.card ≤ U.card+V.card+Nat.log p (5*m)
  omega

theorem vale_div (m : ℕ) :
    lcmUpto (30*m) * (5*m+m).choose m ∣ multi (5*m) * lcmUpto (5*m) :=
  vale_div_of vale_carry m
end
end Coverage.Direct
