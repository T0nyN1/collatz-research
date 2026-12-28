import Coverage.TrioDiv
import Coverage.SidCode
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem trio_word_of (C : type_of% @trio_cell) (D : type_of% @trio_div)
    (J : type_of% @trio_triple)
    {p q M t : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} {X : ℝ}
    (b : TrioBoard p q y a) (d : TrioPath p q M t r) (hM : 10*M≤q)
    (hx : ∀ i<q, 0<y i ∧ (y i:ℝ)≤X) (ht : 6*X<(3:ℝ)^t)
    (i j k l m n : Fin M)
    (he : ∀ u<t, arcShift q i a (r u)+arcShift q j a (r u)+arcShift q k a (r u)=
      arcShift q l a (r u)+arcShift q m a (r u)+arcShift q n a (r u)) :
    [i,j,k].Perm [l,m,n] := by
  have hd (u : Fin M) := C b hM u.isLt
  have h₁ := trio_add (trio_add (hd i) (hd j)) (hd k)
  have h₂ := trio_add (trio_add (hd l) (hd m)) (hd n)
  have dv := D d h₁.rule h₂.rule he
  have height (u : Fin M) : 0<(arcShift q u y (r t):ℝ) ∧ (arcShift q u y (r t):ℝ)≤2*X := by
    obtain ⟨h,h'⟩ := hx _ (arc_at_lt (show u.val≤q by omega) (d.valid t))
    have hp : (0:ℝ)<y (arcAt q u (r t)) := by exact_mod_cast h
    unfold arcShift arcSc
    split <;> push_cast <;> constructor <;> linarith
  apply J b hM (d.valid t)
  apply sub_eq_zero.mp
  apply sid_small_dvd (X:=3*X) dv _ _ (by linarith only [ht])
  all_goals
    simp only [Int.cast_sub,Int.cast_add]
    linarith only [(height i).1,(height i).2,(height j).1,(height j).2,(height k).1,
      (height k).2,(height l).1,(height l).2,(height m).1,(height m).2,(height n).1,(height n).2]

theorem trio_word
    {p q M t : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} {X : ℝ}
    (b : TrioBoard p q y a) (d : TrioPath p q M t r) (hM : 10*M≤q)
    (hx : ∀ i<q, 0<y i ∧ (y i:ℝ)≤X) (ht : 6*X<(3:ℝ)^t)
    (i j k l m n : Fin M)
    (he : ∀ u<t, arcShift q i a (r u)+arcShift q j a (r u)+arcShift q k a (r u)=
      arcShift q l a (r u)+arcShift q m a (r u)+arcShift q n a (r u)) :
    [i,j,k].Perm [l,m,n] :=
  trio_word_of trio_cell trio_div trio_triple b d hM hx ht i j k l m n he
end
end Coverage.Direct
