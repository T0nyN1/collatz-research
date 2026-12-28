import Coverage.SidSum
namespace Coverage.GcdAttack.Trio
open Finset
noncomputable section

variable {G I J K L : Type} [AddCommGroup G] [DecidableEq G]
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Mixed difference count, with all multiplicities retained. -/
def joint (f : I → G) (g : J → G) (h : K → G) (w : L → G) : ℕ :=
  ∑ i, ∑ j, ∑ k, ∑ l, if f i-g j=h k-w l then 1 else 0

def freq (f : I → G) (g : J → G) (z : G) : ℕ :=
  ∑ i, ∑ j, if f i-g j=z then 1 else 0

theorem trio_gram (f : I → G) (g : J → G) (h : K → G) (w : L → G)
    (S : Finset G) (hs : ∀ i j, f i-g j ∈ S) :
    ∑ z ∈ S, freq f g z*freq h w z = joint f g h w := by
  unfold freq joint
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,hs,ite_true]
  simp only [eq_comm]

theorem trio_cauchy (f : I → G) (g : J → G) (h : K → G) (w : L → G) :
    (joint f g h w)^2 ≤ joint f g f g * joint h w h w := by
  let S : Finset G := (univ.image fun p : I × J => f p.1 - g p.2) ∪
    (univ.image fun p : K × L => h p.1 - w p.2)
  have hf (i : I) (j : J) : f i - g j ∈ S := mem_union.mpr
    (.inl (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
  have hh (k : K) (l : L) : h k - w l ∈ S := mem_union.mpr
    (.inr (mem_image.mpr ⟨(k,l),mem_univ _,rfl⟩))
  rw [←trio_gram f g h w S hf,←trio_gram f g f g S hf,←trio_gram h w h w S hh]
  simp only [←sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem trio_swap (f : I → G) (g : J → G) :
    joint f g f g = joint f f g g := by
  unfold joint
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  exact if_congr sub_eq_sub_iff_sub_eq_sub rfl rfl

def regular (f : I → G) (g : J → G) (R : ℕ) : Prop :=
  ∀ i, (∑ j, ∑ k, ∑ l, if f i-g j=g k-g l then (1:ℕ) else 0)=R

theorem trio_joint (f : I → G) (g : J → G) {R : ℕ} (h : regular f g R) :
    joint f g g g = Fintype.card I * R := by
  unfold joint
  simp only [h _,sum_const,card_univ,smul_eq_mul]

theorem trio_weight (f : I → G) (g : J → G) {R : ℕ} (hr : 0<R)
    (hf : regular f g R) (hg : regular g g R) :
    (Fintype.card I)^4*R ≤ joint f f f f*(Fintype.card J)^3 := by
  have a := trio_cauchy f g g g
  have b := trio_cauchy f f g g
  rw [trio_joint _ _ hf,trio_joint _ _ hg,trio_swap] at a
  rw [trio_joint _ _ hg] at b
  have c := (Nat.pow_le_pow_left a 2)
  rw [mul_pow (joint f f g g)] at c
  have d := c.trans (Nat.mul_le_mul_right _ b)
  apply Nat.le_of_mul_le_mul_right _ (show 0<R^3 by positivity)
  calc
    _ = ((Fintype.card I*R)^2)^2 := by ring
    _ ≤ _ := d
    _ = _ := by ring

end
end Coverage.GcdAttack.Trio
