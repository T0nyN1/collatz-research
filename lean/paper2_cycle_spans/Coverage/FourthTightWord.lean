import Coverage.FourthTightData
import Coverage.TrioWord
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct
noncomputable section

theorem tight_triple_of (Arg0 : type_of% @tight_cell) (Arg1 : type_of% @trio_signal)
    {p q M r : ℕ} {y a : ℕ → ℤ} (b : TightBoard p q y a) (hM : 10*(M+q/496)≤q) (hr : r<q)
    (i j k l m n : Fin M)
    (he : arcShift q i y r+arcShift q j y r+arcShift q k y r =
      arcShift q l y r+arcShift q m y r+arcShift q n y r) :
    [i,j,k].Perm [l,m,n] := by
  have hd (u : Fin M) := Arg0 b hM u.isLt
  have hh := Arg1 b.band hM (trio_add (trio_add (hd i) (hd j)) (hd k))
    (trio_add (trio_add (hd l) (hd m)) (hd n)) hr he
  have lo := b.band.low
  have hi := b.band.high
  let f := fun (u v : Fin M) => 2 - arcShift q v a u
  apply trio_diagnose f
  · intro u;unfold f;rw [sid_col_same b.data];norm_num
  · intro u v h
    unfold f
    rw [sid_col_base b.data (by omega) (by omega) (show u.val < v.val from h)]
    ring
  intro u
  rw [trio_counts,trio_counts]
  have h := (hh u (by omega)).2
  dsimp [f] at *
  omega

theorem tight_triple
    {p q M r : ℕ} {y a : ℕ → ℤ} (b : TightBoard p q y a) (hM : 10*(M+q/496)≤q) (hr : r<q)
    (i j k l m n : Fin M)
    (he : arcShift q i y r+arcShift q j y r+arcShift q k y r =
      arcShift q l y r+arcShift q m y r+arcShift q n y r) :
    [i,j,k].Perm [l,m,n] :=
  tight_triple_of tight_cell trio_signal b hM hr i j k l m n he

theorem tight_word_of (Arg0 : type_of% @tight_cell) (Arg1 : type_of% @trio_div) (Arg2 : type_of% @tight_triple)
    {p q M t : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} {X : ℝ}
    (b : TightBoard p q y a) (d : TrioPath p q 0 t r) (hM : 10*(M+q/496)≤q)
    (hx : ∀ i<q, 0<y i ∧ (y i:ℝ)≤X) (ht : 6*X<(3:ℝ)^t)
    (i j k l m n : Fin M)
    (he : ∀ u<t, arcShift q i a (r u)+arcShift q j a (r u)+arcShift q k a (r u)=
      arcShift q l a (r u)+arcShift q m a (r u)+arcShift q n a (r u)) :
    [i,j,k].Perm [l,m,n] := by
  have hd (u : Fin M) := Arg0 b hM u.isLt
  have h₁ := trio_add (trio_add (hd i) (hd j)) (hd k)
  have h₂ := trio_add (trio_add (hd l) (hd m)) (hd n)
  have dv := Arg1 d h₁.rule h₂.rule he
  have height (u : Fin M) : 0<(arcShift q u y (r t):ℝ) ∧ (arcShift q u y (r t):ℝ)≤2*X := by
    obtain ⟨h,h'⟩ := hx _ (arc_at_lt (show u.val≤q by omega) (d.valid t))
    have hp : (0:ℝ)<y (arcAt q u (r t)) := by exact_mod_cast h
    unfold arcShift arcSc
    split <;> push_cast <;> constructor <;> linarith
  apply Arg2 b hM (d.valid t)
  apply sub_eq_zero.mp
  apply sid_small_dvd (X:=3*X) dv _ _ (by linarith only [ht])
  all_goals
    simp only [Int.cast_sub,Int.cast_add]
    linarith only [(height i).1,(height i).2,(height j).1,(height j).2,(height k).1,
      (height k).2,(height l).1,(height l).2,(height m).1,(height m).2,(height n).1,(height n).2]

theorem tight_word
    {p q M t : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} {X : ℝ}
    (b : TightBoard p q y a) (d : TrioPath p q 0 t r) (hM : 10*(M+q/496)≤q)
    (hx : ∀ i<q, 0<y i ∧ (y i:ℝ)≤X) (ht : 6*X<(3:ℝ)^t)
    (i j k l m n : Fin M)
    (he : ∀ u<t, arcShift q i a (r u)+arcShift q j a (r u)+arcShift q k a (r u)=
      arcShift q l a (r u)+arcShift q m a (r u)+arcShift q n a (r u)) :
    [i,j,k].Perm [l,m,n] :=
  tight_word_of tight_cell trio_div tight_triple b d hM hx ht i j k l m n he

end
end Coverage.CoprimeAttack.Fourth
