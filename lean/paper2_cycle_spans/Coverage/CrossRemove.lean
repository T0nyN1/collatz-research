import Coverage.CrossSpan
import Coverage.ArcStop
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def CrossPair (x p q : ℕ) : Prop :=
  ∃ i < p, ∃ j < p, F i x%2=1 ∧ F j x%2=1 ∧
    q*j+p*odds i x+2*p ≤ q*i+p*odds j x ∧ 9*F i x+2 ≤ F j x

theorem cross_fin {x p q i j : ℕ} (d : ArcClock x p q) (hq : 0 < q)
    (he : crossH x p q j+2*p ≤ crossH x p q i)
    (hu : 9*arcOdd x i+2 ≤ arcOdd x j) : CrossPair x p q := by
  have hh := cross_period d
  rw [←hh.map_mod_nat j,←hh.map_mod_nat i] at he
  rw [←d.period.map_mod_nat j,←d.period.map_mod_nat i] at hu
  refine ⟨_,(d.before _).mpr (Nat.mod_lt i hq),_,(d.before _).mpr (Nat.mod_lt j hq),
    d.odd _,d.odd _,?_,hu⟩
  rw [d.atTick,d.atTick]
  unfold crossH at he
  exact_mod_cast (show (q:ℤ)*arcTick x (j%q)+p*(i%q:ℕ)+2*p ≤
    (q:ℤ)*arcTick x (i%q)+p*(j%q:ℕ) by linarith only [he])

theorem cross_divide {p q : ℕ} (hq : 0<q) (h : 1 < q.gcd p) :
    0 < q/(q.gcd p) ∧ q/(q.gcd p)<q ∧ q*(p/(q.gcd p))=p*(q/(q.gcd p)) := by
  have hd := Nat.gcd_dvd_left q p
  have hd' := Nat.gcd_dvd_right q p
  have hg : 0<q.gcd p := by omega
  refine ⟨Nat.div_pos (Nat.le_of_dvd hq hd) hg,Nat.div_lt_self hq h,?_⟩
  apply Nat.mul_right_cancel hg
  rw [mul_assoc,Nat.div_mul_cancel hd',mul_assoc,Nat.div_mul_cancel hd,mul_comm]

theorem cross_remove_of (K : type_of% @cross_flip) (V : type_of% @cross_span)
    (C : type_of% @arc_ticks) (T0 : type_of% @arc_turn)
    {x p : ℕ} (hx : 0<x) (hp : 0<p) (he : F p x=x)
    (hm : ∀ t, 0<t → t<p → F t x ≠ x)
    (hg : 1 < (odds p x).gcd p) (ht : ¬CrossPair x p (odds p x)) :
    ∃ j, F j x=1 := by
  by_contra! hn
  have l : ArcLoop x p (odds p x) := ⟨⟨hx,hn⟩,hp,he,rfl,arc_simple he hm⟩
  have hq : 0 < odds p x := by have := (T0 l.bad hp he l.count).1; omega
  obtain ⟨h₁,h₂,h₃⟩ := cross_divide hq hg
  obtain ⟨i,hi⟩ := K l h₁ h₂ h₃
  apply ht
  rcases V l h₃ hi with ⟨_,_,hv,hu⟩ | ⟨hv,hu⟩
  · exact cross_fin (C l) hq hv.ge hu.ge
  exact cross_fin (C l) hq hv.le hu

theorem cross_remove {x p : ℕ} (hx : 0<x) (hp : 0<p) (he : F p x=x)
    (hm : ∀ t, 0<t → t<p → F t x ≠ x)
    (hg : 1 < (odds p x).gcd p) (ht : ¬CrossPair x p (odds p x)) :
    ∃ j, F j x=1 :=
  cross_remove_of cross_flip cross_span arc_ticks arc_turn hx hp he hm hg ht
end
end Coverage.Direct
