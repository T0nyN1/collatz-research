import Coverage.RayRoot
namespace Coverage.Guard
open Collatz InverseBudget InverseOpt FirstMerge Finset

/-- One actual preimage for each value in a finite target set. -/
theorem representatives (f : ℕ → ℕ) (S : Finset ℕ) (P : ℕ → Prop)
    (h : ∀ y ∈ S, ∃ x, P x ∧ f x = y) :
    ∃ R : Finset ℕ, (∀ x ∈ R, P x) ∧ Set.InjOn f ↑R ∧ R.image f = S ∧ R.card = S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert y S hy ih =>
    obtain ⟨x,hx,he⟩ := h y (mem_insert_self _ _)
    obtain ⟨R,hR,hi,hf,hc⟩ := ih (fun z hz => h z (mem_insert_of_mem hz))
    have hxy : ∀ z ∈ R, f z ≠ f x := by
      intro z hz hz'
      exact hy (hf ▸ mem_image.mpr ⟨z,hz,hz'.trans he⟩)
    have hxr : x ∉ R := fun h => hxy x h rfl
    refine ⟨insert x R,?_,?_,by rw [image_insert,he,hf],by simp [hxr,hy,hc]⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hx
      exact hR _ hz
    intro a ha b hb h'
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · rfl
    · exact (hxy b hb' h'.symm).elim
    · exact (hxy a ha' h').elim
    · exact hi ha' hb' h'

def trail (A : Finset ℕ) (d : ℕ) :=
  (A ×ˢ range d).image (fun p => F p.2 p.1)

theorem on_trail {x d : ℕ} {A : Finset ℕ} :
    x ∈ trail A d ↔ ∃ a ∈ A, ∃ t < d, F t a = x := by
  simp [trail]
  grind

theorem contain {A S : Finset ℕ}
    (h : ∀ x ∈ S, ∃ a ∈ A, ∃ t, F t a = x) : ∃ D, S ⊆ trail A D := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | @insert y S _ ih =>
    obtain ⟨D,hD⟩ := ih (fun z hz => h z (mem_insert_of_mem hz))
    obtain ⟨a,ha,t,he⟩ := h y (mem_insert_self _ _)
    refine ⟨D+t+1,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact on_trail.mpr ⟨a,ha,t,by omega,he⟩
    obtain ⟨b,hb,s,hs,he'⟩ := on_trail.mp (hD hz)
    exact on_trail.mpr ⟨b,hb,s,by omega,he'⟩

theorem shift_loss {A S : Finset ℕ} (d : ℕ)
    (h : ∀ x ∈ S, ∃ a ∈ A, ∃ t, F t a = x) :
    S.card ≤ (S.image (F d)).card + d*A.card := by
  obtain ⟨D,hD⟩ := contain h
  let U := trail A D
  have hu : U ⊆ trail A d ∪ U.image (F d) := by
    intro x hx
    obtain ⟨a,ha,t,ht,rfl⟩ := on_trail.mp hx
    by_cases htd : t<d
    · exact mem_union_left _ (on_trail.mpr ⟨a,ha,t,htd,rfl⟩)
    refine mem_union_right _ (mem_image.mpr ⟨F (t-d) a,
      on_trail.mpr ⟨a,ha,_,by omega,rfl⟩,?_⟩)
    rw [← addF,Nat.sub_add_cancel (by omega)]
  have hl : (trail A d).card ≤ d*A.card := by
    simpa only [trail,card_product,card_range,mul_comm] using
      (card_image_le (s:=A ×ˢ range d) (f:=fun p => F p.2 p.1))
  have h0 : U.image (F d) ⊆ S.image (F d) ∪ (U \ S).image (F d) := by
    rw [← image_union]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x,by simp [hx],rfl⟩
  have h1 := (card_le_card hu).trans (card_union_le _ _)
  have h2 := (card_le_card h0).trans (card_union_le _ _)
  have h3 := card_image_le (s:=U \ S) (f:=F d)
  have h4 : (U \ S).card = U.card - S.card := card_sdiff_of_subset hD
  have h5 : S.card ≤ U.card := card_le_card hD
  omega

theorem union_bound {A S : Finset ℕ} {n : ℕ} (hi : ∀ x ∈ S, x < 32^n)
    (h : ∀ x ∈ S, ∃ a ∈ A, ∃ t, F t a = x) :
    S.card ≤ 29^n + 2*27^n + 5*n*A.card := by
  obtain ⟨R,hR,hi',_,hc⟩ := representatives (F (5*n)) (S.image (F (5*n))) (· ∈ S)
    (fun _ hy => mem_image.mp hy)
  have hh := packing_at R n hi' (fun x hx => hi x (hR x hx))
  rw [hc] at hh
  exact (shift_loss (5*n) h).trans (Nat.add_le_add_right hh _)

end Coverage.Guard
