import Coverage.TrioCountLetters
namespace Coverage.GcdAttack.Trio
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] {M s : ℕ}

def uniqueSums (f : Fin M → G) (z : Fin M → Fin s → ℤ) : Prop :=
  ∀ i j k l m n, f i+f j+f k=f l+f m+f n → z i+z j+z k=z l+z m+z n →
    ([i,j,k] : List (Fin M)).Perm [l,m,n]

def tailRange (v : Fin s → ℤ) : Prop :=
  ∀ t, -1 ≤ v t ∧ v t ≤ 2

def tailCode (v : Fin s → ℤ) : Fin s → Fin 4 :=
  fun t => ⟨(v t + 1).toNat%4,Nat.mod_lt _ (by decide)⟩

theorem trio_tail_inj {v w : Fin s → ℤ} (hv : tailRange v) (hw : tailRange w)
    (h : tailCode v=tailCode w) : v=w := by
  funext t
  have he := congrArg Fin.val (congrFun h t)
  change (v t+1).toNat%4=(w t+1).toNat%4 at he
  have := hv t
  have := hw t
  omega

variable {f : Fin M → G} {z : Fin M → Fin s → ℤ}

theorem trio_tail_diff (hz : ∀ i t, z i t=0 ∨ z i t=1) (i j : Fin M) :
    tailRange (z i-z j) := by
  intro t
  simp only [Pi.sub_apply]
  have := hz i t
  have := hz j t
  omega

theorem trio_tail_triple (hz : ∀ i t, z i t=0 ∨ z i t=1) (i j k : Fin M) :
    tailRange (z i+z j-z k) := by
  intro t
  simp only [Pi.sub_apply,Pi.add_apply]
  have := hz i t
  have := hz j t
  have := hz k t
  omega

theorem trio_pair_perm {i j m n : Fin M} (p : ([i,j] : List (Fin M)).Perm [m,n]) :
    i=m ∧ j=n ∨ i=n ∧ j=m := by
  have he : i=m ∨ i=n := by simpa using p.mem_iff.mp (show i∈[i,j] by simp)
  rcases he with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using p.cons_inv⟩
  · have h : ([i,j] : List (Fin M)).Perm [i,m] := p.trans (List.Perm.swap _ _ _)
    exact Or.inr ⟨rfl,by simpa using h.cons_inv⟩

theorem trio_diff_unique (hu : uniqueSums f z) {i j k l : Fin M}
    (h₁ : f i=f j) (h₂ : f k=f l) (hne : i≠j) (he : z i-z j=z k-z l) :
    i=k ∧ j=l := by
  have hf : f i+f l=f k+f j := by rw [h₁,h₂,add_comm]
  have hz := sub_eq_sub_iff_add_eq_add.mp he
  have h := hu i i l i k j (by rw [add_assoc,hf,add_assoc]) (by rw [add_assoc,hz,add_assoc])
  rcases trio_pair_perm h.cons_inv with hp|hp
  · exact ⟨hp.1,hp.2.symm⟩
  exact False.elim (hne hp.1)

theorem trio_triple_unique (hu : uniqueSums f z) {i j k m n p l : Fin M}
    (h₁ : f i+f j=f k+f l) (h₂ : f m+f n=f p+f l) (hi : i≠k) (hj : j≠k)
    (ho : decide (i≤j)=decide (m≤n))
    (he : z i+z j-z k=z m+z n-z p) : i=m ∧ j=n ∧ k=p := by
  have hf : f i+f j+f p=f m+f n+f k := by rw [h₁,h₂]; abel
  have hz := sub_eq_sub_iff_add_eq_add.mp he
  have h := hu i j p m n k hf hz
  have hk : k=p := by
    have hk : k∈[i,j,p] := h.mem_iff.mpr (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    exact (hk.resolve_left hi.symm).resolve_left hj.symm
  subst p
  have hp : ([i,j] : List (Fin M)).Perm [m,n] :=
    (List.perm_append_right_iff [k]).mp h
  rcases trio_pair_perm hp with h|⟨rfl,rfl⟩
  · exact ⟨h.1,h.2,rfl⟩
  have h : i=j := by
    by_cases hb : i≤j <;> by_cases hc : j ≤ i <;> simp [hb,hc] at ho <;> omega
  exact ⟨h,h.symm,rfl⟩

end
end Coverage.GcdAttack.Trio
