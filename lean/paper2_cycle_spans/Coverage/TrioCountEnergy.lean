import Coverage.TrioCountPack
namespace Coverage.GcdAttack.Trio
open Finset
noncomputable section

theorem trio_upper {G : Type} [AddCommGroup G] [DecidableEq G] {M s : ℕ}
    (f : Fin M → G) (z : Fin M → Fin s → ℤ)
    (hz : ∀ i t, z i t=0 ∨ z i t=1) (hu : uniqueSums f z) :
    joint f f f f ≤ 2*M^2+4*M*4^s := by
  let S := univ.filter (fun p : Fin M × Fin M × Fin M × Fin M =>
     f p.1 - f p.2.1 = f p.2.2.1 - f p.2.2.2)
  have he : joint f f f f = S.card := by
    simp only [joint,S,card_filter,Fintype.sum_prod_type]
  let code : S → QuadCode M s := fun p =>
    quadCode z p.val.1 p.val.2.2.2 p.val.2.2.1 p.val.2.1
  have inj : Function.Injective code := by
    rintro ⟨⟨i,j,k,l⟩,h⟩ ⟨⟨a,b,c,d⟩,h'⟩ eq
    have h₁ : f i+f l=f k+f j := sub_eq_sub_iff_add_eq_add.mp (mem_filter.mp h).2
    have h₂ : f a+f d=f c+f b := sub_eq_sub_iff_add_eq_add.mp (mem_filter.mp h').2
    obtain ⟨rfl,rfl,rfl,rfl⟩ := trio_pack_inj hu hz h₁ h₂ eq
    rfl
  rw [he,←trio_pack_card]
  exact (Fintype.card_coe S).symm.le.trans (Fintype.card_le_of_injective code inj)

/-- A three-sum code with multiplicity has bounded size in the mixed alphabet. -/
theorem trio_energy_of (LB : type_of% @trio_lower) (UB : type_of% @trio_upper)
    {M u v s : ℕ}
    (x : Fin M → Fin u → ℤ) (y : Fin M → Fin v → ℤ × ℤ) (z : Fin M → Fin s → ℤ)
    (hx : ∀ i t, x i t=0 ∨ x i t=1)
    (hy : ∀ i t, y i t=(0,0) ∨ y i t=(1,0) ∨ y i t=(1,1))
    (hz : ∀ i t, z i t=0 ∨ z i t=1)
    (uniq : ∀ i j k l m n, x i+x j+x k=x l+x m+x n → y i+y j+y k=y l+y m+y n →
      z i+z j+z k=z l+z m+z n → ([i,j,k] : List (Fin M)).Perm [l,m,n]) :
    M^4*3^u*5^v ≤ (2*M^2+4*M*4^s)*8^u*27^v := by
  let f : Fin M → Prefix u v := fun i => (x i,y i)
  have hu : uniqueSums f z := by
    intro i j k l m n he
    exact uniq i j k l m n (congrArg Prod.fst he) (congrArg Prod.snd he)
  exact (LB x y hx hy).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (UB f z hz hu)))

theorem trio_energy {M u v s : ℕ}
    (x : Fin M → Fin u → ℤ) (y : Fin M → Fin v → ℤ × ℤ) (z : Fin M → Fin s → ℤ)
    (hx : ∀ i t, x i t=0 ∨ x i t=1)
    (hy : ∀ i t, y i t=(0,0) ∨ y i t=(1,0) ∨ y i t=(1,1))
    (hz : ∀ i t, z i t=0 ∨ z i t=1)
    (uniq : ∀ i j k l m n, x i+x j+x k=x l+x m+x n → y i+y j+y k=y l+y m+y n →
      z i+z j+z k=z l+z m+z n → ([i,j,k] : List (Fin M)).Perm [l,m,n]) :
    M^4*3^u*5^v ≤ (2*M^2+4*M*4^s)*8^u*27^v :=
  trio_energy_of trio_lower trio_upper x y z hx hy hz uniq

end
end Coverage.GcdAttack.Trio
