import Coverage.ShadePowers
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

def Smooth (a : ℕ) := ∃ i j : ℕ, a=3^i*2^j

theorem smooth_pos {a : ℕ} (h : Smooth a) : 0<a := by
  obtain ⟨i,j,rfl⟩ := h
  positivity

theorem shade_near_of (P : type_of% @shade_powers) :
    ∀ ε : ℝ, 0<ε → ∃ a b, Smooth a ∧ Smooth b ∧ 1<(a:ℝ)/b ∧ (a:ℝ)/b<1+ε := by
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hp : 0<(m:ℝ) := (by positivity : 0<1/ε).trans hm
  have hs : 1<(m:ℝ)*ε := (div_lt_iff₀ he).mp hm
  have hn (i : ℕ) : 0≤tone i*(m:ℝ) :=
    mul_nonneg (le_trans zero_le_one (P.1 i).1) hp.le
  let slot : ℕ → Fin (2*m) := fun i => ⟨⌊tone i*(m:ℝ)⌋₊,by
    rw [Nat.floor_lt (hn i)]
    push_cast
    exact mul_lt_mul_of_pos_right (P.1 i).2 hp⟩
  obtain ⟨i,j,hnj,hij⟩ := Finite.exists_ne_map_eq_of_infinite slot
  have hdist : tone i≠tone j := P.2.ne hnj
  have sub (i j : ℕ) (hc : slot i=slot j) (hlt : tone j<tone i) :
      ∃ a b, Smooth a ∧ Smooth b ∧ 1<(a:ℝ)/b ∧ (a:ℝ)/b<1+ε := by
    have hc' : ⌊tone i*(m:ℝ)⌋₊=⌊tone j*(m:ℝ)⌋₊ := congrArg Fin.val hc
    have hh := Nat.lt_floor_add_one (tone i*(m:ℝ))
    rw [hc'] at hh
    have hlt' : tone i<tone j+ε := by
      apply lt_of_mul_lt_mul_right _ hp.le
      linarith [Nat.floor_le (hn j)]
    have ht : 0<tone j := zero_lt_one.trans_le (P.1 j).1
    refine ⟨3^i*2^depth2 j,3^j*2^depth2 i,⟨_,_,rfl⟩,⟨_,_,rfl⟩,?_⟩
    push_cast
    rw [show (3:ℝ)^i*2^depth2 j/(3^j*2^depth2 i)=tone i/tone j by
      unfold tone;field_simp]
    rw [lt_div_iff₀ ht,div_lt_iff₀ ht]
    constructor
    · simpa using hlt
    · nlinarith [(P.1 j).1]
  rcases lt_or_gt_of_ne hdist with h|h
  · exact sub j i hij.symm h
  · exact sub i j hij h

theorem shade_near (ε : ℝ) (he : 0<ε) :
    ∃ a b, Smooth a ∧ Smooth b ∧ 1<(a:ℝ)/b ∧ (a:ℝ)/b<1+ε :=
  shade_near_of shade_powers ε he

end
end Coverage.Shade
