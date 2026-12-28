import Coverage.TrioRatioOdd

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


/-- A zero-cost transfer is confined to an odd first argument whose triple branches at two. -/
theorem ratio_reduce_of (Arg0 : type_of% @ratio_large) (Arg1 : type_of% @ratio_stay) (Arg2 : type_of% @first_even) (Arg3 : type_of% @ratio_five) (Arg4 : type_of% @ratio_seven) (Arg5 : type_of% @ratio_one) (Arg6 : type_of% @FlowBridge.prepend) {b : ℕ} (hf : ¬RollHit (3*b) b) :
    (b%2=1 ∧ (∃ r, FirstEven (3*b) r ∧ F r (3*b)%4=2) ∧ RatioPair b b 0) ∨
    (∃ w n, 0<n ∧ RatioPair b w n) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    have hh := Arg0 hf
    by_cases ho : b%2=1
    · have stay {r : ℕ} (hr : FirstEven (3*b) r) (he : F r (3*b)%4=2) :
          b%2=1 ∧ (∃ r, FirstEven (3*b) r ∧ F r (3*b)%4=2) ∧ RatioPair b b 0 :=
        ⟨ho,⟨r,hr,he⟩,Arg1 hf hr he⟩
      by_cases h₁ : b%8=3
      · obtain ⟨hr,he⟩ := flow_first_one (by omega : 3*b%8=1)
        exact Or.inl (stay hr he)
      by_cases h₂ : b%16=9
      · obtain ⟨hr,he⟩ := flow_first_two (by omega : 3*b%16=11)
        exact Or.inl (stay hr he)
      by_cases h₃ : b%8=5
      · obtain ⟨r,hr⟩ := Arg2 (3*b)
        by_cases he : F r (3*b)%4=2
        · exact Or.inl (stay hr he)
        exact Or.inr ⟨_,2,by decide,Arg3 hf h₃ hr (by have := hr.1;omega)⟩
      by_cases h₄ : b%8=7
      · exact Or.inr (Arg4 hf h₄)
      have hz : (b-1)/16≠0 := by omega
      obtain ⟨k,d,hd,hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz 4 (by decide)
      have ha : b=4^(2+k)*d+1 := by
        rw [pow_add,mul_assoc,←hk]
        norm_num
        omega
      exact Or.inr (Arg5 hf (by omega) ha hd)
    have hi : F 1 (3*b)=3*(b/2) := by
      change T (3*b)=_
      unfold T
      split_ifs <;> omega
    have hl : F 1 b=b/2 := by
      change T b=_
      unfold T
      split_ifs <;> omega
    have hg : ¬RollHit (3*(b/2)) (b/2) := fun h =>
      hf (RollHit.trans ⟨1,0,hi⟩ (h.trans ⟨0,1,hl.symm⟩))
    have hw : ∃ w n, RatioPair (b/2) w n := by
      rcases ih (b/2) (by omega) hg with ⟨_,_,h⟩|⟨w,n,_,h⟩
      · exact ⟨_,_,h⟩
      exact ⟨w,n,h⟩
    obtain ⟨w,n,hw⟩ := hw
    refine Or.inr ⟨w,1+n,by omega,?_⟩
    rcases hw with ⟨h,g⟩|⟨h,g⟩
    · exact Or.inl ⟨(Arg6 h) hi,(Arg6 g) hl⟩
    exact Or.inr ⟨(Arg6 h) hi,(Arg6 g) hl⟩

theorem ratio_reduce {b : ℕ} (hf : ¬RollHit (3*b) b) :
    (b%2=1 ∧ (∃ r, FirstEven (3*b) r ∧ F r (3*b)%4=2) ∧ RatioPair b b 0) ∨
    (∃ w n, 0<n ∧ RatioPair b w n) :=
  ratio_reduce_of ratio_large ratio_stay first_even ratio_five ratio_seven ratio_one FlowBridge.prepend hf

theorem ratio_total_of (Arg0 : type_of% @ratio_reduce) {b : ℕ} (hf : ¬RollHit (3*b) b) : ∃ w n, RatioPair b w n := by
  rcases Arg0 hf with ⟨_,_,h⟩|⟨w,n,_,h⟩
  · exact ⟨b,0,h⟩
  exact ⟨w,n,h⟩

theorem ratio_total {b : ℕ} (hf : ¬RollHit (3*b) b) : ∃ w n, RatioPair b w n :=
  ratio_total_of ratio_reduce hf

theorem ratio_two_of (Arg0 : type_of% @ratio_total) (Arg1 : type_of% @FlowBridge.join) (Arg2 : type_of% @FlowBridge.prepend) {b : ℕ} (ho : b%2=1) (hf : ¬RollHit (9*(2*b)+2) (2*b)) :
    ∃ w n, 0<n ∧ FlowAdvance (2*b) w n := by
  have hi : F 2 (9*(2*b)+2)=F 1 (3*b) := by
    change T (T (9*(2*b)+2))=T (3*b)
    unfold T
    split_ifs <;> omega
  have hl : F 1 (2*b)=b := by
    change T (2*b)=_
    unfold T
    split_ifs <;> omega
  have hg : ¬RollHit (3*b) b := fun h =>
    hf (RollHit.trans ⟨2,1,hi⟩ (h.trans ⟨0,1,hl.symm⟩))
  have h₁ : FlowBridge (9*(2*b)+2) (3*b) 1 := by
    refine ⟨1,hi,?_⟩
    change 2<T (3*b)
    unfold T
    split_ifs <;> omega
  obtain ⟨w,n,h⟩ := Arg0 hg
  refine ⟨w,1+n,by omega,?_⟩
  rcases h with ⟨h,g⟩|⟨h,g⟩
  · exact Or.inl ⟨(Arg1 h₁) h,(Arg2 g) hl⟩
  exact Or.inr ⟨(Arg1 h₁) h,(Arg2 g) hl⟩

theorem ratio_two {b : ℕ} (ho : b%2=1) (hf : ¬RollHit (9*(2*b)+2) (2*b)) :
    ∃ w n, 0<n ∧ FlowAdvance (2*b) w n :=
  ratio_two_of ratio_total FlowBridge.join FlowBridge.prepend ho hf

end
end Coverage.GcdAttack.Trio

