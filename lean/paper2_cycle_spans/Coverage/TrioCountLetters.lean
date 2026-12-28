import Coverage.TrioCountGram
namespace Coverage.GcdAttack.Trio
open Finset
noncomputable section

variable {G H J K : Type} [AddCommGroup G] [DecidableEq G]
  [AddCommGroup H] [DecidableEq H] [Fintype J] [Fintype K]

def row (a : G) (g : J → G) : ℕ :=
  ∑ j, ∑ k, ∑ l, if a - g j = g k - g l then 1 else 0

def letters {n : ℕ} (g : J → G) (j : Fin n → J) : Fin n → G := fun t => g (j t)

theorem trio_tensor {n R : ℕ} (a : Fin n → G) (g : J → G)
    (h : ∀ t, row (a t) g = R) :
    row a (letters g) = R^n := by
  have he : row a (letters g) = ∏ t, row (a t) g := by
    unfold row
    simp only [Fintype.prod_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    simp only [prod_boole,mem_univ,true_implies]
    apply if_congr _ rfl rfl
    exact funext_iff
  rw [he]
  simp only [h,prod_const,card_univ,Fintype.card_fin]

private theorem trio_pair_sum (f : J → ℕ) (g : K → ℕ) :
    (∑ i : J × K, f i.1 * g i.2) = (∑ i, f i)*(∑ i, g i) := by
  simp only [Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]

theorem trio_row_prod (a : G) (b : H) (g : J → G) (h : K → H) :
    row (a,b) (fun p : J × K => (g p.1,h p.2)) = row a g * row b h := by
  unfold row
  rw [←trio_pair_sum]
  apply sum_congr rfl
  intro i _
  rw [←trio_pair_sum]
  apply sum_congr rfl
  intro j _
  rw [←trio_pair_sum]
  apply sum_congr rfl
  intro k _
  change (if (a - g i.1,b - h i.2) = (g j.1 - g k.1,h j.2 - h k.2) then (1:ℕ) else 0) = _
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

def binary : Fin 2 → ℤ := ![0,1]

def ternary : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(1,1)]

theorem trio_row_bit {a : ℤ} (h : a=0 ∨ a=1) : row a binary = 3 := by
  rcases h with rfl|rfl <;> decide

theorem trio_row_tri {a : ℤ × ℤ} (h : a=(0,0) ∨ a=(1,0) ∨ a=(1,1)) : row a ternary = 5 := by
  rcases h with rfl|rfl|rfl <;> decide

abbrev Full (u v : ℕ) := (Fin u → Fin 2) × (Fin v → Fin 3)

abbrev Prefix (u v : ℕ) := (Fin u → ℤ) × (Fin v → ℤ × ℤ)

def allWords {u v : ℕ} (p : Full u v) : Prefix u v :=
  (letters binary p.1,letters ternary p.2)

theorem trio_row_word {u v : ℕ} (a : Fin u → ℤ) (b : Fin v → ℤ × ℤ)
    (ha : ∀ i, a i=0 ∨ a i=1)
    (hb : ∀ i, b i=(0,0) ∨ b i=(1,0) ∨ b i=(1,1)) :
    row (a,b) allWords = 3^u*5^v := by
  exact (trio_row_prod a b (letters binary) (letters ternary)).trans
    (congrArg₂ (· * ·) (trio_tensor a binary (fun i => trio_row_bit (ha i)))
      (trio_tensor b ternary (fun i => trio_row_tri (hb i))))

theorem trio_row_all {u v : ℕ} : regular (@allWords u v) allWords (3^u*5^v) := by
  intro i
  apply trio_row_word
  · intro t
    exact (show ∀ j, binary j=0 ∨ binary j=1 by decide) (i.1 t)
  · intro t
    exact (show ∀ j, ternary j=(0,0) ∨ ternary j=(1,0) ∨ ternary j=(1,1) by decide) (i.2 t)

theorem trio_lower {M u v : ℕ} (x : Fin M → Fin u → ℤ) (y : Fin M → Fin v → ℤ × ℤ)
    (hx : ∀ i t, x i t=0 ∨ x i t=1)
    (hy : ∀ i t, y i t=(0,0) ∨ y i t=(1,0) ∨ y i t=(1,1)) :
    let f : Fin M → Prefix u v := fun i => (x i,y i)
    M^4*3^u*5^v ≤ joint f f f f*8^u*27^v := by
  intro f
  have hf : regular f allWords (3^u*5^v) :=
    fun i => trio_row_word (x i) (y i) (hx i) (hy i)
  have he := trio_weight f allWords (by positivity) hf trio_row_all
  rw [Fintype.card_fin] at he
  have hn : (Fintype.card (Full u v))^3=8^u*27^v := by
    simp only [Full,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mul_pow]
    rw [←pow_mul,←pow_mul,Nat.mul_comm u,Nat.mul_comm v,pow_mul,pow_mul]
    rfl
  rw [hn] at he
  simpa only [mul_assoc] using he

end
end Coverage.GcdAttack.Trio
