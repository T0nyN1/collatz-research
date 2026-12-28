import Comparator
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1500000

namespace InverseOpt
open Collatz
theorem any_endpoint (y : ℕ → ℕ) (k : ℕ) (odd : ∀ i < k, y i % 2 = 1)
    (step : ∀ i < k, y (i+1)=U (y i))
    (inj : ∀ i < k, ∀ j < k, y i=y j → i=j)
    (pos : 0 < y 0) :
    2^clock y k * y k < 2^331 * 3^k * y 0 := by
  let S := (Finset.range k).image y
  have pack : ∀ j : ℕ, (S.filter (fun x => x < 32^j)).card ≤ 29^j + 2*27^j + 5*j := by
    intro n
    have ins : (S.filter (fun x => x < 32^n)) ⊆
        ((Finset.range k).filter (fun i => y i < 32^n)).image y := by
      intro x hx
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,b⟩,rfl⟩
    apply (Finset.card_le_card ins).trans
    apply Finset.card_image_le.trans
    cases k with
    | zero => simp
    | succ t =>
      exact packing_U y t n (fun i h => odd i (by omega)) (fun i h => step i (by omega))
        (fun i hi j hj => inj i (by omega) j (by omega))
  have l : ∀ x ∈ S, 1 ≤ x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have h := odd i (Finset.mem_range.mp hi)
    omega
  have a := product_bound 1 (by decide) S pack l
  have ie : Set.InjOn y ↑(Finset.range k) :=
    fun i hi j hj => inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  unfold S at a
  rw [Finset.prod_image ie] at a
  rw [show max 1 bound = 2^330 by decide] at a
  push_cast at a
  have w := mul_lt_mul_of_pos_left a (show 0 < (3:ℚ)^k * y 0 by positivity)
  have h : (2:ℚ)^clock y k * y k < 2^331 * 3^k * y 0 := by
    rw [expansion y k odd step]
    linarith only [w]
  exact_mod_cast h

theorem drift (y : ℕ → ℕ) (odd : ∀ i, y i % 2 = 1)
    (step : ∀ i, y (i+1)=U (y i)) (inj : Function.Injective y)
    (b : ℕ) : ∃ K, ∀ k ≥ K, b * 2^clock y k < 3^k := by
  classical
  let f := fun v : ℕ => if h : ∃ i, y i = v then Classical.choose h else 0
  let C := 2^331 * y 0
  let K := ∑ v ∈ Finset.range (b*C), f v
  refine ⟨K+1,?_⟩
  intro k hk
  have h : b*C ≤ y k := by
    by_contra! lt
    have h1 : f (y k) ≤ K :=
      Finset.single_le_sum (f:=f) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr lt)
    have h2 : f (y k) = k := by
      unfold f
      rw [dite_eq_left (show ∃ i, y i=y k from ⟨k,rfl⟩)]
      exact inj (Classical.choose_spec (show ∃ i, y i=y k from ⟨k,rfl⟩))
    omega
  have e := any_endpoint y k (fun i _ => odd i) (fun i _ => step i)
    (fun i _ j _ => @inj i j) (by have h0 := odd 0; omega)
  have h3 := lt_of_le_of_lt (Nat.mul_le_mul_left (2^clock y k) h) e
  apply Nat.lt_of_mul_lt_mul_right (a:=C)
  calc _ = 2^clock y k * (b*C) := by ring
       _ < _ := h3
       _ = _ := by unfold C; ring

#print axioms any_endpoint
#print axioms drift
end InverseOpt
