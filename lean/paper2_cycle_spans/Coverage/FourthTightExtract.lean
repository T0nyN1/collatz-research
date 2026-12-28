import Coverage.FourthTightWord
import Coverage.FourthTightFreeze
import Coverage.TrioExtract
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Finset

theorem pull_perm {N M : ℕ} (e : Fin N ↪ Fin M) {i j k l m n : Fin N}
    (h : [e i,e j,e k].Perm [e l,e m,e n]) : [i,j,k].Perm [l,m,n] := by
  let : Nonempty (Fin N) := ⟨i⟩
  have he := Function.leftInverse_invFun e.injective
  have hg := h.map (Function.invFun e)
  simpa only [List.map_cons,List.map_nil,he i,he j,he k,he l,he m,he n] using hg

theorem tight_extract_of (Arg0 : type_of% @tight_freeze) (Arg1 : type_of% @tight_word) (Arg2 : type_of% @tight_cell) {p q M t n : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} {X : ℝ}
    (b : TightBoard p q y a) (d : TrioPath p q 0 t r) (hM : 10*(M+q/496) ≤ q)
    (hm : M=128*27^n/2^n+1) (hs : (hot p q (M+q/496) t r).card ≤ 2*n/75+1)
    (hx : ∀ i < q, 0 < y i ∧ (y i:ℝ) ≤ X) (ht : 6*X < (3:ℝ)^t) :
    ∃ f : Fin (64*53^n/4^n+1) → ℕ → ℤ, TrioBits t (trioMask p q r) f := by
  have hd (i : Fin M) := Arg2 b hM i.isLt
  let g : Fin M → ℕ → Bool := fun i u => decide (arcShift q i a (r u)=1)
  obtain ⟨e,he⟩ := Arg0 g hm hs
  refine ⟨fun i u => arcShift q (e i) a (r u)-1,?_,?_,?_⟩
  · intro i u
    have := (hd (e i)).bound _ (d.valid u)
    omega
  · intro i u hu
    simp only [trioMask,decide_eq_true_eq] at hu
    rw [d.step]
    have := (hd (e i)).down _ (d.valid u) hu
    omega
  intro i j k l m w hv
  apply pull_perm e
  apply Arg1 b d hM hx ht
  intro u hu
  by_cases ho : q+r u < p
  · have h := hv u hu (by simp [trioMask,ho])
    omega
  by_cases hz : p+(M+q/496) ≤ q+r u
  · have ha (v : Fin M) := (hd v).endval _ (d.valid u) hz
    rw [ha,ha,ha,ha,ha,ha]
  have hh : u ∈ hot p q (M+q/496) t r :=
    mem_filter.mpr ⟨mem_range.mpr hu,by omega⟩
  have eq (a₁ a₂ : Fin (64*53^n/4^n+1)) :
      arcShift q (e a₁) a (r u) = arcShift q (e a₂) a (r u) := by
    have h₁ := (hd (e a₁)).bound _ (d.valid u)
    have h₂ := (hd (e a₂)).bound _ (d.valid u)
    have h₃ := he a₁ a₂ u hh
    simp only [g,decide_eq_decide] at h₃
    omega
  rw [eq i l,eq j m,eq k w]

theorem tight_extract {p q M t n : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} {X : ℝ}
    (b : TightBoard p q y a) (d : TrioPath p q 0 t r) (hM : 10*(M+q/496) ≤ q)
    (hm : M=128*27^n/2^n+1) (hs : (hot p q (M+q/496) t r).card ≤ 2*n/75+1)
    (hx : ∀ i < q, 0 < y i ∧ (y i:ℝ) ≤ X) (ht : 6*X < (3:ℝ)^t) :
    ∃ f : Fin (64*53^n/4^n+1) → ℕ → ℤ, TrioBits t (trioMask p q r) f :=
  tight_extract_of tight_freeze tight_word tight_cell b d hM hm hs hx ht

end Coverage.CoprimeAttack.Fourth
