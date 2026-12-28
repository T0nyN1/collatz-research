import Coverage.Forward
namespace Coverage
open Collatz InverseBudget Finset

/-- Reverse the integer z along a true segment. On the same word, the
    rational input a ends below 4. The inequality avoids rational iteration.
    The integer coordinate need not end below 4. -/
def Gate (j n : ℕ) (a : ℚ) (z : ℕ) : Prop :=
  ∃ u s : ℕ, s ≤ j ∧ odds s u ≤ n ∧ orbit T s u = z ∧
    (3:ℚ)^odds s u * ((u:ℚ)-4) < 2^s * ((z:ℚ)-a)

def Fz (z : ℕ) : ℕ := (2*z-1)/3

theorem gate_zero {n z : ℕ} {a : ℚ} (h : Gate 0 n a z) : a < 4 := by
  obtain ⟨u,s,hs,_,hz,hh⟩ := h
  have : s = 0 := by omega
  subst s
  simp only [orbit_zero] at hz
  subst z
  simp only [odds,pow_zero,one_mul] at hh
  linarith

theorem gate_split {j n z : ℕ} {a : ℚ} (ha : 4 ≤ a) (h : Gate (j+1) n a z) :
    Gate j n (2*a) (2*z) ∨
    (0 < n ∧ z%3 = 2 ∧ Gate j (n-1) ((2*a-1)/3) (Fz z)) := by
  obtain ⟨u,s,hs,ho,hz,hh⟩ := h
  cases s with
  | zero =>
    exact (not_lt.mpr ha (gate_zero (n:=n) (z:=z) ⟨u,0,le_rfl,ho,hz,hh⟩)).elim
  | succ s =>
    rw [orbit_succ'] at hz
    rw [odds] at ho hh
    rw [pow_succ (2:ℚ)] at hh
    set v := orbit T s u
    unfold T at hz
    split at hz
    · have hv : v=2*z := by omega
      have he : v%2=0 := by omega
      rw [he,add_zero] at hh
      left
      refine ⟨u,s,by omega,by omega,hv,?_⟩
      push_cast; linarith
    · have hv : v=Fz z := by unfold Fz; omega
      have he : v%2=1 := by omega
      rw [he,pow_succ] at hh
      right
      refine ⟨by omega,by omega,u,s,by omega,by omega,hv,?_⟩
      have hq : (Fz z:ℚ) = (2*(z:ℚ)-1)/3 := by
        have : 3*(Fz z:ℚ)+1 = 2*(z:ℚ) := by exact_mod_cast (show 3*Fz z + 1 = 2*z by omega)
        linarith
      rw [hq]
      linarith

theorem gate_join {a A B C : ℚ} (ha : 4 ≤ a) (hC : 0 ≤ C)
    (he : (2*a+2)^2 * A ≤ C) (hf : (2*a+5)^2 * B ≤ 3*C) :
    (a+2)^2 * (A+B) ≤ C := by
  let p := (2*a+2)^2
  let q := (2*a+5)^2
  have h : (a+2)^2*(q+3*p) ≤ p*q := by
    have hr : 0 ≤ a-4 := by linarith
    have hp : 0 ≤ 4*(a-4)^3 + 47*(a-4)^2 + 140*(a-4) + 16 := by positivity
    unfold p q; linarith
  have ha0 : 0 ≤ a := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < p*q by unfold p q; positivity)
  calc
    _ = (a+2)^2 * (q*(p*A)+p*(q*B)) := by ring
    _ ≤ (a+2)^2 * (q*C+p*(3*C)) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left he (by unfold q; positivity))
        (mul_le_mul_of_nonneg_left hf (by unfold p; positivity))) (sq_nonneg _)
    _ = (a+2)^2*(q+3*p)*C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hC

theorem gate_bound {j n : ℕ} {a : ℚ} {Z : Finset ℕ}
    (ha : 0 ≤ a) (hz : Separate n Z) (ht : ∀ z ∈ Z, Gate j n a z) :
    (a+2)^2 * (Z.card:ℚ) ≤ 36 * 3^n := by
  classical
  induction j generalizing n a Z with
  | _ =>
    by_cases h : a < 4
    · have hz' : Z.card ≤ 3^n := by
        simpa using oneClass (a:=0) (k:=0) (c:=0) (Nat.zero_le n) hz
          (fun z _ => ⟨z,by simp⟩)
      have hua : (a+2)^2 ≤ 36 := by nlinarith
      exact mul_le_mul hua (by exact_mod_cast hz') (by positivity) (by norm_num)
    push Not at h
    first
    | have he : Z = ∅ := eq_empty_of_forall_notMem fun z hy => (not_lt.mpr h) (gate_zero (ht z hy))
      simp [he]
    | rename_i j ih
      let E := Z.filter (fun z => Gate j n (2*a) (2*z))
      let F := Z.filter (fun z => 0 < n ∧ z%3 = 2 ∧ Gate j (n-1) ((2*a-1)/3) (Fz z))
      have hc : Z.card ≤ E.card + F.card := by
        apply le_trans _ (card_union_le _ _)
        apply card_le_card
        intro z hy
        rcases gate_split h (ht z hy) with he | hf
        · exact mem_union_left _ (mem_filter.mpr ⟨hy,he⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hy,hf⟩)
      have hce : (2*a+2)^2 * (E.card:ℚ) ≤ 36*3^n := by
        let e := fun z : ℕ => 2*z
        have hi : Set.InjOn e E := fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hh
        rw [← card_image_of_injOn hi]
        apply ih (by positivity)
        · intro u hu v hv heq
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
          obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
          exact congrArg e (hz.sub (filter_subset _ _) x hx y hy
            (Nat.ModEq.cancel_left_of_coprime (c:=2)
              (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 3 2)) heq))
        · intro u hu
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
          exact (mem_filter.mp hx).2
      have hcf : (2*a+5)^2 * (F.card:ℚ) ≤ 3*(36*3^n) := by
        by_cases hne : F.Nonempty
        case neg => rw [not_nonempty_iff_eq_empty.mp hne]; simp
        obtain ⟨z,hfz⟩ := hne
        have hn := (mem_filter.mp hfz).2.1
        have he (w) (hw : w ∈ F) : 3*Fz w+1=2*w := by
          have := (mem_filter.mp hw).2.2.1
          unfold Fz; omega
        have hi : Set.InjOn Fz F := by
          intro u hu v hv hh
          have h1 := he u hu
          have h2 := he v hv
          omega
        have hfi : ((2*a-1)/3+2)^2 * ((F.image Fz).card:ℚ) ≤ 36 * 3^(n-1) := by
          apply ih (by linarith)
          · intro u hu v hv heq
            obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
            obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
            have hmod := (heq.mul_left' 3).add_right 1
            rw [he x hx,he y hy,← pow_succ',Nat.sub_add_cancel hn] at hmod
            exact congrArg Fz (hz.sub (filter_subset _ _) x hx y hy
              (Nat.ModEq.cancel_left_of_coprime (c:=2)
                (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 3 2)) hmod))
          · intro u hu
            obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
            exact (mem_filter.mp hx).2.2.2
        rw [card_image_of_injOn hi] at hfi
        have hp : (3:ℚ)^n = 3*3^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel hn]
        rw [hp]
        linarith
      apply le_trans _ (gate_join h (by positivity) hce hcf)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (sq_nonneg _)
end Coverage
