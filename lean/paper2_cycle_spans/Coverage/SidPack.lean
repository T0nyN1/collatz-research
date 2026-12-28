import Coverage.SidSelect
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Finset

def SidUnique (t : ℕ) {k : ℕ} (W : Fin k → ℕ → ℤ) : Prop :=
  ∀ i j m n, i ≠ j → (∀ h < 3*t, W i h - W j h = W m h - W n h) → i=m ∧ j=n

theorem sid_encode {k : ℕ} {A B : Type} [Fintype A] [Fintype B] (P : Fin k → A)
    (D : Fin k → Fin k → B)
    (he : ∀ i j m n, i ≠ j → P i=P j → P m=P n → D i j=D m n → i=m) :
    k ≤ Fintype.card A + Fintype.card B := by
  classical
  by_cases hk : k=0
  · omega
  let _ : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  let f := fun i => Function.invFun P (P i)
  have hf (i) : P (f i)=P i := Function.invFun_eq ⟨i,rfl⟩
  let E := fun i => if i=f i then Sum.inl (P i) else Sum.inr (D i (f i))
  have hi : Function.Injective E := by
    intro i j h
    unfold E at h
    split_ifs at h with h₁ h₂ h₃ <;> simp only [Sum.inl.injEq,Sum.inr.injEq] at h
    · exact h₁.trans ((congrArg (Function.invFun P) h).trans h₂.symm)
    · exact he _ _ _ _ h₁ (hf i).symm (hf j).symm h
  simpa only [Fintype.card_fin,Fintype.card_sum] using Fintype.card_le_of_injective E hi

def sidTr (z : ℤ) : Fin 3 := ⟨z.toNat%3,Nat.mod_lt _ (by decide)⟩

theorem sid_pack {p q t k : ℕ} {S U : Finset ℕ} {W : Fin k → ℕ → ℤ}
    (hs : SidSelection p q t S U) (hu : SidUnique t W)
    (hb : ∀ i h, 1 ≤ W i h ∧ W i h ≤ 2)
    (hp : ∀ i, ∀ h ∈ S, W i h ≤ W i (h-1)) : k ≤ 2*3^t := by
  let P : Fin k → (↥S → Fin 3) := fun i h => sidTr (W i h+W i (h.val-1)-2)
  let D : Fin k → Fin k → (↥U → Fin 3) := fun i j h => sidTr (W i h-W j h+1)
  have eq (i j) (h : P i=P j) (r) (hr : r ∈ S) :
      W i r=W j r ∧ W i (r-1)=W j (r-1) := by
    have ht := congrArg Fin.val (congrFun h ⟨r,hr⟩)
    have hi := hp i r hr
    have hj := hp j r hr
    have := hb i r
    have := hb j r
    have := hb i (r-1)
    have := hb j (r-1)
    dsimp only [P,sidTr] at ht
    omega
  have he (i j m n) (hij : i ≠ j) (h₁ : P i=P j) (h₂ : P m=P n) (h₃ : D i j=D m n) :
      i=m := by
    refine (hu i j m n hij ?_).1
    intro r hr
    rcases hs.total r hr with ha|ha|ha
    · rw [(eq i j h₁ r ha).1,(eq m n h₂ r ha).1,sub_self,sub_self]
    · have h₄ := (eq i j h₁ _ ha).2
      have h₅ := (eq m n h₂ _ ha).2
      simp only [Nat.add_sub_cancel] at h₄ h₅
      rw [h₄,h₅,sub_self,sub_self]
    have ht := congrArg Fin.val (congrFun h₃ ⟨r,ha⟩)
    have := hb i r
    have := hb j r
    have := hb m r
    have := hb n r
    dsimp only [D,sidTr] at ht
    omega
  have hl := sid_encode P D he
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    Fintype.card_coe,hs.first,hs.last,←two_mul] at hl
  exact hl
end
end Coverage.Direct
