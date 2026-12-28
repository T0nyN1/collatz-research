import Coverage.TrioSignal
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

theorem trio_counts {M : ℕ} (i j k : Fin M) (f : Fin M → ℤ) :
    ∑ r, ([i,j,k].count r : ℤ)*f r = f i+f j+f k := by
  simp only [List.count_cons,List.count_nil,beq_iff_eq,Nat.cast_add,Nat.cast_ite,
    Nat.cast_zero,Nat.cast_one,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib]
  simp only [sum_const_zero,sum_ite_eq,mem_univ,ite_true]
  ring

theorem trio_diagnose {M : ℕ} (f : Fin M → Fin M → ℤ)
    (hdiag : ∀ i, f i i=1) (hzero : ∀ i j, i<j → f i j=0)
    (l w : List (Fin M))
    (he : ∀ i, ∑ r, (l.count r : ℤ)*f i r = ∑ r, (w.count r : ℤ)*f i r) :
    l.Perm w := by
  rw [List.perm_iff_count]
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hv := he i
    rw [←add_sum_erase _ _ (mem_univ i),←add_sum_erase _ _ (mem_univ i),hdiag,mul_one,mul_one] at hv
    have hsum : (∑ r ∈ univ.erase i, (l.count r : ℤ)*f i r) =
        ∑ r ∈ univ.erase i, (w.count r : ℤ)*f i r := by
      apply sum_congr rfl
      intro r hr
      rcases lt_or_gt_of_ne (mem_erase.mp hr).1 with h|h
      · rw [ih _ h]
      rw [hzero _ _ h,mul_zero,mul_zero]
    omega

theorem trio_triple_of (C : type_of% @trio_cell) (S : type_of% @trio_signal)
    {p q M r : ℕ} {y a : ℕ → ℤ} (b : TrioBoard p q y a) (hM : 10*M≤q) (hr : r<q)
    (i j k l m n : Fin M)
    (he : arcShift q i y r+arcShift q j y r+arcShift q k y r =
      arcShift q l y r+arcShift q m y r+arcShift q n y r) :
    [i,j,k].Perm [l,m,n] := by
  have hd (u : Fin M) := C b hM u.isLt
  have hh := S b.band hM (trio_add (trio_add (hd i) (hd j)) (hd k))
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

theorem trio_triple {p q M r : ℕ} {y a : ℕ → ℤ} (b : TrioBoard p q y a)
    (hM : 10*M≤q) (hr : r<q) (i j k l m n : Fin M)
    (he : arcShift q i y r+arcShift q j y r+arcShift q k y r =
      arcShift q l y r+arcShift q m y r+arcShift q n y r) :
    [i,j,k].Perm [l,m,n] :=
  trio_triple_of trio_cell trio_signal b hM hr i j k l m n he
end
end Coverage.Direct
