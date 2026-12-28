import Coverage.TrioQuiet
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Finset

def hot (p q M t : ℕ) (r : ℕ → ℕ) :=
  (range t).filter (fun i => p ≤ q+r i ∧ q+r i < p+M)

theorem tight_path {p q M t E : ℕ} (b : ArcBand p q) (ht : t*M < q*(E+1)) :
    ∃ r, TrioPath p q 0 t r ∧ (hot p q M t r).card ≤ E := by
  let f := fun (i : ℕ) => (arcJump p q)^[i]
  have hv (i j : ℕ) (hj : j<q) : f i j<q := by
    unfold f
    induction i with
    | zero => exact hj
    | succ i ih => rw [Function.iterate_succ_apply'];exact arc_lt b ih
  have hinj (i u v : ℕ) (hu : u<q) (hw : v<q) (h : f i u=f i v) : u=v := by
    unfold f at h
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
      exact ih (trio_jump_unique b (hv i _ hu) (hv i _ hw) h)
  let bad := fun i => (range q).filter (fun j => p≤q+f i j ∧ q+f i j<p+M)
  have card (i) : (bad i).card≤M := by
    rw [←card_range M]
    apply card_le_card_of_injOn (fun j => q+f i j-p)
    · intro j hj
      have := (mem_filter.mp hj).2
      exact mem_range.mpr (show q+f i j-p<M by omega)
    intro u hu v hw h
    change q+f i u-p=q+f i v-p at h
    have ha := (mem_filter.mp hu).2
    have hb := (mem_filter.mp hw).2
    exact hinj i _ _ (mem_range.mp (mem_filter.mp hu).1)
      (mem_range.mp (mem_filter.mp hw).1) (by omega)
  have hsmall : (∑ j ∈ range q, (hot p q M t (fun i => f i j)).card) ≤ t*M := by
    simp only [hot,card_filter]
    rw [sum_comm]
    have h := sum_le_sum (s:=range t) (fun i _ => card i)
    simpa only [bad,card_filter,sum_const,card_range,smul_eq_mul] using h
  by_contra! h
  have hh (j : ℕ) (hj : j ∈ range q) :
      E+1 ≤ (hot p q M t (fun i => f i j)).card := by
    have hd : TrioPath p q 0 t (fun i => f i j) :=
      ⟨fun i => hv i j (mem_range.mp hj),fun i => Function.iterate_succ_apply' _ i j,
        fun _ _ h => h⟩
    exact h _ hd
  have hg := sum_le_sum hh
  rw [sum_const,card_range,smul_eq_mul] at hg
  exact ht.not_ge (hg.trans hsmall)

theorem tight_average {p q n M t : ℕ} (b : ArcBand p q)
    (hn : 251 ≤ n) (hm : 20*n*M < q) (ht : t=661*n/50+8) :
    ∃ r, TrioPath p q 0 t r ∧ (hot p q (M+q/496) t r).card ≤ 2*n/75+1 := by
  apply tight_path b
  have he : t ≤ 496*(2*n/75+1) := by omega
  have hq : t*M < q := (Nat.mul_le_mul_right M (by omega : t ≤ 20*n)).trans_lt hm
  have hu : t*(q/496) ≤ q*(2*n/75+1) := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 496)
    linarith only [Nat.mul_le_mul_right (q/496) he,
      Nat.mul_le_mul_left (2*n/75+1) (Nat.div_mul_le_self q 496)]
  linarith only [hq,hu]

end Coverage.CoprimeAttack.Fourth
