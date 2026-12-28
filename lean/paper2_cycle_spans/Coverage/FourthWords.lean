import Coverage.FourthGap
namespace Coverage.CoprimeAttack.Fourth
open Finset

def pell : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n+2 => 2*pell (n+1)+pell n

def words : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | 1 => {[-1],[0],[1]}
  | n+2 =>
    ((words (n+1)).image fun l => 0::l) ∪
    ((words (n+1)).image fun l => (if l.headD 0 < 0 then -1 else 1)::l) ∪
    ((words n).image fun l => (-1)::0::l)

theorem word_card (n : ℕ) : (words n).card ≤ pell n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [words,pell,two_mul]
    apply le_trans (card_union_le _ _)
    exact Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans h₁) (card_image_le.trans h₁)))
      (card_image_le.trans h₀)

def encode : ℕ → (ℕ → ℤ) → List ℤ
  | 0, _ => []
  | n+1, f => f 0 :: encode n (fun j => f (j+1))

theorem word_mem {n : ℕ} {f : ℕ → ℤ}
    (hb : ∀ i < n, -1 ≤ f i ∧ f i ≤ 1)
    (hs : ∀ i, i+1 < n → -1 ≤ f i-f (i+1) ∧ f i-f (i+1) ≤ 1) :
    encode n f ∈ words n := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero => simp [encode,words]
  | one =>
    have := hb 0 (by omega)
    simp [encode,words]
    omega
  | more n h₀ h₁ =>
    have ht : encode (n+1) (fun i => f (i+1)) ∈ words (n+1) :=
      h₁ (fun i hi => hb _ (by omega)) (fun i hi => hs _ (by omega))
    have hu : encode n (fun i => f (i+2)) ∈ words n :=
      h₀ (fun i hi => hb _ (by omega)) (fun i hi => hs _ (by omega))
    have := hb 0 (by omega)
    have := hb 1 (by omega)
    have hh := hs 0 (by omega)
    rw [words,encode,mem_union,mem_union]
    by_cases hz : f 0 = 0
    · left;left
      exact mem_image.mpr ⟨_,ht,by rw [hz]⟩
    by_cases hn : f 0 = -1 ∧ f 1 = 0
    · right
      apply mem_image.mpr
      refine ⟨_,hu,?_⟩
      rw [encode,hn.1,hn.2]
    left;right
    apply mem_image.mpr
    refine ⟨_,ht,?_⟩
    simp only [encode,List.headD_cons,List.cons.injEq,and_true]
    change (if f 1 < 0 then (-1:ℤ) else 1) = f 0
    change -1 ≤ f 0-f 1 ∧ f 0-f 1 ≤ 1 at hh
    by_cases h : f 1 < 0
    · rw [ite_eq_left h]; omega
    rw [ite_eq_right h]; omega

theorem word_eq {n : ℕ} {f g : ℕ → ℤ} (h : encode n f = encode n g) :
    ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => omega
  | succ n ih =>
    simp only [encode,List.cons.injEq] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by omega)

end Coverage.CoprimeAttack.Fourth
