import Coverage.TrioCountTail
namespace Coverage.GcdAttack.Trio
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] {M s : ℕ}
  {f : Fin M → G} {z : Fin M → Fin s → ℤ}

abbrev CancelCode (M s : ℕ) := Fin M × (Fin M ⊕ (Fin s → Fin 4))

abbrev QuadCode (M s : ℕ) :=
  (Bool × CancelCode M s) ⊕ (Bool × Fin M × (Fin s → Fin 4))

/-- A cancellation can leave distinct indices with identical prefixes.
    The nonzero tail difference records this case. -/
def cancelCode (z : Fin M → Fin s → ℤ) (a b c : Fin M) : CancelCode M s :=
  (a,if b=c then Sum.inl b else Sum.inr (tailCode (z b-z c)))

def quadCode (z : Fin M → Fin s → ℤ) (i j k l : Fin M) : QuadCode M s :=
  if i=k then .inl (false,cancelCode z i j l)
  else if j=k then .inl (true,cancelCode z j i l)
  else .inr (decide (i≤j),l,tailCode (z i+z j-z k))

theorem trio_cancel_inj (hu : uniqueSums f z) (hz : ∀ i t, z i t=0 ∨ z i t=1)
    {a b c r t u : Fin M} (h₁ : f b=f c) (h₂ : f t=f u)
    (h : cancelCode z a b c=cancelCode z r t u) : a=r ∧ b=t ∧ c=u := by
  simp only [cancelCode,Prod.mk.injEq] at h
  refine ⟨h.1,?_⟩
  have he := h.2
  by_cases hbc : b=c
  · by_cases htu : t=u
    · simp [hbc,htu] at he
      exact ⟨by rw [hbc,htu,he],he⟩
    simp [hbc,htu] at he
  by_cases htu : t=u
  · simp [hbc,htu] at he
  simp [hbc,htu] at he
  exact trio_diff_unique hu h₁ h₂ hbc
    (trio_tail_inj (trio_tail_diff hz _ _) (trio_tail_diff hz _ _) he)

theorem trio_pack_inj (hu : uniqueSums f z) (hz : ∀ i t, z i t=0 ∨ z i t=1)
    {i j k l a b c d : Fin M} (h₁ : f i+f j=f k+f l) (h₂ : f a+f b=f c+f d)
    (h : quadCode z i j k l=quadCode z a b c d) : i=a ∧ j=b ∧ k=c ∧ l=d := by
  unfold quadCode at h
  by_cases hik : i=k
  · subst k
    by_cases hac : a=c
    · subst c
      simp only [ite_true,Sum.inl.injEq,Prod.mk.injEq,true_and] at h
      obtain ⟨ha,hb,hd⟩ := trio_cancel_inj hu hz (add_left_cancel h₁) (add_left_cancel h₂) h
      exact ⟨ha,hb,ha,hd⟩
    by_cases hbc : b=c <;> simp [hac,hbc] at h
  by_cases hjk : j=k
  · subst k
    by_cases hac : a=c
    · simp [hik,hac] at h
    by_cases hbc : b=c
    · subst c
      simp only [ite_eq_right hik,ite_eq_right hac,ite_true,Sum.inl.injEq,Prod.mk.injEq,true_and] at h
      rw [add_comm (f i)] at h₁
      rw [add_comm (f a)] at h₂
      obtain ⟨hb,ha,hd⟩ := trio_cancel_inj hu hz (add_left_cancel h₁) (add_left_cancel h₂) h
      exact ⟨ha,hb,hb,hd⟩
    simp [hik,hac,hbc] at h
  by_cases hac : a=c
  · simp [hik,hjk,hac] at h
  by_cases hbc : b=c
  · simp [hik,hjk,hac,hbc] at h
  simp only [ite_eq_right hik,ite_eq_right hjk,ite_eq_right hac,ite_eq_right hbc,
    Sum.inr.injEq,Prod.mk.injEq] at h
  obtain ⟨hord,rfl,ht⟩ := h
  have he := trio_tail_inj (trio_tail_triple hz i j k) (trio_tail_triple hz a b c) ht
  obtain ⟨ha,hb,hc⟩ := trio_triple_unique hu h₁ h₂ hik hjk hord he
  exact ⟨ha,hb,hc,rfl⟩

theorem trio_pack_card (M s : ℕ) :
    Fintype.card (QuadCode M s) = 2*M^2+4*M*4^s := by
  simp only [QuadCode,CancelCode,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_fun]
  ring

end
end Coverage.GcdAttack.Trio
