import Coverage.ReverseFan
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

def FourthBound (x : ℕ) : Prop := ∀ j, arcOdd x j≤4*x

theorem fourth_step_of (Arg0 : type_of% @arc_time) (Arg1 : type_of% @four_strip) {x : ℕ} (hx : LeastBad x) (hb : FourthBound x) (i : ℕ) :
    (arcLen x i=1 ∨ arcLen x i=2) ∧ ShortOdd (arcOdd x i) (arcOdd x (i+1)) := by
  obtain ⟨_,_,hp,he⟩ := Arg0 hx.1.1 i
  have hl := Arg1 hx (hx.1.along _) (hb i) he
  have hg : arcLen x i=1 ∨ arcLen x i=2 := by omega
  refine ⟨hg,?_⟩
  unfold ShortOdd
  rcases hg with hg|hg <;> rw [hg] at he <;> norm_num at he <;> omega

theorem fourth_step {x : ℕ} (hx : LeastBad x) (hb : FourthBound x) (i : ℕ) :
    (arcLen x i=1 ∨ arcLen x i=2) ∧ ShortOdd (arcOdd x i) (arcOdd x (i+1)) :=
  fourth_step_of arc_time four_strip hx hb i

theorem fourth_loop_of (Arg0 : type_of% @fourth_step) (Arg1 : type_of% @third_back) {x : ℕ} (hx : LeastBad x) (hb : FourthBound x) :
    ∃ p q, 0<p ∧ 0<q ∧ F p x=x ∧ arcOdd x q=x := by
  have hc : (range (4*x+1)).card < (range (4*x+2)).card := by simp
  have hm : Set.MapsTo (arcOdd x) ↑(range (4*x+2)) ↑(range (4*x+1)) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hb i))
  obtain ⟨i,_,j,_,hd,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  have hz : arcOdd x 0=x := by
    rw [arcOdd,show arcTick x 0=0 by exact arc_unique hx.1.1 rfl (least_odd hx)]
    rfl
  have walk (r q : ℕ) (hr : arcOdd x r=arcOdd x (r+q)) : arcOdd x q=x := by
    induction r with
    | zero => rw [Nat.zero_add,hz] at hr;exact hr.symm
    | succ k ih =>
      rw [show k+1+q=k+q+1 by omega] at hr
      have hf := (Arg0 hx hb k).2
      rw [hr] at hf
      exact ih (Arg1 hf (Arg0 hx hb (k+q)).2)
  obtain ⟨q,hq,hq'⟩ : ∃ q, 0<q ∧ arcOdd x q=x := by
    rcases lt_or_gt_of_ne hd with hl|hl
    · exact ⟨j-i,by omega,walk i _ (by rw [Nat.add_sub_of_le hl.le];exact he)⟩
    exact ⟨i-j,by omega,walk j _ (by rw [Nat.add_sub_of_le hl.le];exact he.symm)⟩
  have := arc_mono hx.1.1 hq
  exact ⟨arcTick x q,q,by omega,hq,hq',hq'⟩

theorem fourth_loop {x : ℕ} (hx : LeastBad x) (hb : FourthBound x) :
    ∃ p q, 0<p ∧ 0<q ∧ F p x=x ∧ arcOdd x q=x :=
  fourth_loop_of fourth_step third_back hx hb

theorem fourth_residue {x a b c d e : ℕ} (hx : 100<x)
    (ha : x≤a) (hb : x≤b) (hc : x≤c) (hd : x≤d) (he : e≤4*x)
    (e₁ : ShortOdd a x) (e₂ : ShortOdd b a) (e₃ : ShortOdd c b)
    (e₄ : ShortOdd d c) (e₅ : ShortOdd e d) :
    x%81=28 ∨ x%81=37 ∨ x%243=82 := by
  by_cases hl : d<3*x
  · have := third_residue (by omega : 14<x) ha hb hc hd hl e₁ e₂ e₃ e₄
    omega
  have h₁ : 3*a+1=4*x := e₁.resolve_left (by omega)
  have h₂ : 3*b+1=4*a := e₂.resolve_left (by omega)
  unfold ShortOdd at e₃ e₄ e₅
  have hh : 512*x=243*e+431 := by omega
  right;right
  change x ≡ 82 [MOD 243]
  apply Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 243 512=1 by decide)
  unfold Nat.ModEq
  rw [hh,Nat.mul_add_mod]

theorem fourth_least_of (Arg0 : type_of% @fourth_loop) (Arg1 : type_of% @fourth_step) {x : ℕ} (hx : LeastBad x) (hb : FourthBound x) :
    (∃ p, 0<p ∧ F p x=x) ∧ (x%81=28 ∨ x%81=37 ∨ x%243=82) := by
  obtain ⟨p,q,hp,hq,he,hf⟩ := Arg0 hx hb
  have prev (i : ℕ) : ∃ j, ShortOdd (arcOdd x j) (arcOdd x i) := by
    cases i with
    | zero =>
      have hz : arcOdd x 0=x := by
        rw [arcOdd,show arcTick x 0=0 by exact arc_unique hx.1.1 rfl (least_odd hx)]
        rfl
      have h := (Arg1 hx hb (q-1)).2
      rw [Nat.sub_add_cancel hq,hf] at h
      exact ⟨q-1,by rw [hz];exact h⟩
    | succ i => exact ⟨i,(Arg1 hx hb i).2⟩
  have hl (j : ℕ) : x≤arcOdd x j := hx.2 _ (hx.1.along _)
  have hm : 196608≤x := Pay.low_floor Pay.low_check hx.1
  obtain ⟨a,ha⟩ := prev q
  rw [hf] at ha
  obtain ⟨b,hb'⟩ := prev a
  obtain ⟨c,hc⟩ := prev b
  obtain ⟨d,hd⟩ := prev c
  obtain ⟨e,he'⟩ := prev d
  exact ⟨⟨p,hp,he⟩,fourth_residue (by omega : 100<x) (hl a) (hl b) (hl c)
    (hl d) (hb e) ha hb' hc hd he'⟩

theorem fourth_least {x : ℕ} (hx : LeastBad x) (hb : FourthBound x) :
    (∃ p, 0<p ∧ F p x=x) ∧ (x%81=28 ∨ x%81=37 ∨ x%243=82) :=
  fourth_least_of fourth_loop fourth_step hx hb

end
end Coverage.Direct
