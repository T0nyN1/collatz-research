import Coverage.CrossOverlap
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def CrossNarrow (x p q : ℕ) : Prop :=
  ∀ i < p, ∀ j < p, F i x%2=1 → F j x%2=1 →
    q*i+p*odds j x ≤ q*j+p*odds i x+2*p

theorem cross_cap {x p q : ℕ} (c : ArcClock x p q) (hq : 0<q)
    (ht : CrossNarrow x p q) : CrossCap x p q := by
  intro i j
  have hp := cross_period c
  rw [←hp.map_mod_nat i,←hp.map_mod_nat j]
  have he := ht _ ((c.before _).mpr (Nat.mod_lt i hq))
    _ ((c.before _).mpr (Nat.mod_lt j hq)) (c.odd _) (c.odd _)
  rw [c.atTick,c.atTick] at he
  have hh : (q:ℤ)*arcTick x (i%q)+p*(j%q:ℕ) ≤ (q:ℤ)*arcTick x (j%q)+p*(i%q:ℕ)+2*p := by
    exact_mod_cast he
  unfold crossH
  omega

theorem cross_strict_of (R : type_of% @cross_run) (L : type_of% @cross_layer)
    (O : type_of% @cross_overlap) (C : type_of% @arc_ticks) (T0 : type_of% @arc_turn)
    {x p : ℕ} (hx : 0<x) (hp : 0<p) (he : F p x=x)
    (hm : ∀ t, 0<t → t<p → F t x ≠ x)
    (hg : 3 ≤ (odds p x).gcd p) (ht : CrossNarrow x p (odds p x)) :
    ∃ j, F j x=1 := by
  by_contra! hn
  let q := odds p x
  have l : ArcLoop x p q := ⟨⟨hx,hn⟩,hp,he,rfl,arc_simple he hm⟩
  have hq : 0<q := by have := (T0 l.bad hp he l.count).1; omega
  change 3 ≤ q.gcd p at hg
  obtain ⟨h₁,h₂,h₃⟩ := cross_divide (p:=p) hq (by omega)
  obtain ⟨i,hi⟩ := R l h₁ h₂ h₃
  obtain ⟨t,_,hr⟩ := L l (cross_cap (C l) hq ht) h₁ h₂ rfl h₃ hi
  apply O l h₁ _ h₃ hi hr
  have hh := Nat.mul_le_mul_left (q/q.gcd p) hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left q p)] at hh
  omega

theorem cross_strict {x p : ℕ} (hx : 0<x) (hp : 0<p) (he : F p x=x)
    (hm : ∀ t, 0<t → t<p → F t x ≠ x)
    (hg : 3 ≤ (odds p x).gcd p) (ht : CrossNarrow x p (odds p x)) :
    ∃ j, F j x=1 :=
  cross_strict_of cross_run cross_layer cross_overlap arc_ticks arc_turn hx hp he hm hg ht
end
end Coverage.Direct
