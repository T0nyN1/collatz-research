import Coverage.ThirdCut
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

private theorem third_zero {x : ℕ} (hx : LeastBad x) : arcOdd x 0=x := by
  have hv : arcTick x 0=0 := arc_unique hx.1.1 rfl (least_odd hx)
  rw [arcOdd,hv];rfl

theorem third_loop_of (S : type_of% @third_steps) (B : type_of% @third_back)
    {x : ℕ} (hx : LeastBad x) (hb : ThirdBound x) :
    ∃ p q, 0<p ∧ 0<q ∧ F p x=x ∧ arcOdd x q=x := by
  have hc : (range (3*x)).card < (range (3*x+1)).card := by simp
  have hm : Set.MapsTo (arcOdd x) ↑(range (3*x+1)) ↑(range (3*x)) :=
    fun i _ => mem_range.mpr (hb i)
  obtain ⟨i,_,j,_,hd,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  have walk (r q : ℕ) (hr : arcOdd x r=arcOdd x (r+q)) : arcOdd x q=x := by
    induction r with
    | zero => rw [Nat.zero_add,third_zero hx] at hr;exact hr.symm
    | succ k ih =>
      rw [show k+1+q=k+q+1 by omega] at hr
      have hf := (S hx hb k).2
      rw [hr] at hf
      exact ih (B hf (S hx hb (k+q)).2)
  obtain ⟨q,hq,hq'⟩ : ∃ q, 0<q ∧ arcOdd x q=x := by
    rcases lt_or_gt_of_ne hd with hl|hl
    · exact ⟨j-i,by omega,walk i _ (by rw [Nat.add_sub_of_le hl.le];exact he)⟩
    exact ⟨i-j,by omega,walk j _ (by rw [Nat.add_sub_of_le hl.le];exact he.symm)⟩
  have := arc_mono hx.1.1 hq
  exact ⟨arcTick x q,q,by omega,hq,hq',hq'⟩

theorem third_loop {x : ℕ} (hx : LeastBad x) (hb : ThirdBound x) :
    ∃ p q, 0<p ∧ 0<q ∧ F p x=x ∧ arcOdd x q=x :=
  third_loop_of third_steps third_back hx hb

theorem third_residue {x a b c d : ℕ} (hx : 14<x) (ha : x≤a) (hb : x≤b)
    (_hc : x≤c) (hd : x≤d) (he : d<3*x)
    (e₁ : ShortOdd a x) (e₂ : ShortOdd b a) (e₃ : ShortOdd c b) (e₄ : ShortOdd d c) :
    x%81=28 ∨ x%81=37 := by
  have h1 : 3*a+1=4*x := e₁.resolve_left (by omega)
  have h2 : 3*b+1=4*a := e₂.resolve_left (by omega)
  rcases e₃ with h3|h3
  · have h4 : 3*d+1=4*c := e₄.resolve_left (by omega)
    have hh : 128*x=81*d+119 := by omega
    right
    change x ≡ 37 [MOD 81]
    apply Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 81 128=1 by decide)
    unfold Nat.ModEq
    rw [hh,Nat.mul_add_mod]
  · have h4 : 3*d+1=2*c := e₄.resolve_right (by omega)
    have hh : 128*x=81*d+101 := by omega
    left
    change x ≡ 28 [MOD 81]
    apply Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 81 128=1 by decide)
    unfold Nat.ModEq
    rw [hh,Nat.mul_add_mod]

end
end Coverage.Direct
