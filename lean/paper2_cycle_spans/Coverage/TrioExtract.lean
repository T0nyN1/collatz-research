import Coverage.TrioWord
import Coverage.TrioPattern
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

structure TrioBits {M : ℕ} (t : ℕ) (g : ℕ → Bool) (f : Fin M → ℕ → ℤ) : Prop where
  bit : ∀ i u, f i u=0 ∨ f i u=1
  down : ∀ i u, g u=true → f i (u+1)≤f i u
  unique : ∀ i j k l m n, (∀ u<t, g u=true →
    f i u+f j u+f k u=f l u+f m u+f n u) → [i,j,k].Perm [l,m,n]

theorem trio_extract_of (C : type_of% @trio_cell) (W : type_of% @trio_word)
    {p q M t : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} {X : ℝ}
    (b : TrioBoard p q y a) (d : TrioPath p q M t r) (hM : 10*M≤q)
    (hx : ∀ i<q, 0<y i ∧ (y i:ℝ)≤X) (ht : 6*X<(3:ℝ)^t) :
    ∃ f : Fin M → ℕ → ℤ, TrioBits t (trioMask p q r) f := by
  have hd (i : Fin M) := C b hM i.isLt
  refine ⟨fun i u => arcShift q i a (r u)-1,?_,?_,?_⟩
  · intro i u
    have := (hd i).bound _ (d.valid u)
    omega
  · intro i u hu
    simp only [trioMask,decide_eq_true_eq] at hu
    rw [d.step]
    have := (hd i).down _ (d.valid u) hu
    omega
  intro i j k l m n he
  apply W b d hM hx ht
  intro u hu
  by_cases hh : q+r u<p
  · have h := he u hu (by simp [trioMask,hh])
    omega
  have ha (v : Fin M) := (hd v).endval _ (d.valid u) (d.quiet u hu (by omega))
  rw [ha,ha,ha,ha,ha,ha]

theorem trio_extract
    {p q M t : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} {X : ℝ}
    (b : TrioBoard p q y a) (d : TrioPath p q M t r) (hM : 10*M≤q)
    (hx : ∀ i<q, 0<y i ∧ (y i:ℝ)≤X) (ht : 6*X<(3:ℝ)^t) :
    ∃ f : Fin M → ℕ → ℤ, TrioBits t (trioMask p q r) f :=
  trio_extract_of trio_cell trio_word b d hM hx ht
end
end Coverage.Direct
