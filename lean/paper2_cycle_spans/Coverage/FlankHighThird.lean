import Coverage.FlankHighPower

namespace Coverage.CoprimeAttack.FlankHigh
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Coverage.GcdAttack.Trio
noncomputable section


theorem high_anchor_of (S : type_of% @Coverage.shift) (u : ℕ) :
    F 9 (27*(512*u+1)-1)=F 9 (9*(512*u+1)+2) := by
  have hy : F 9 (26+2^9*(27*u))=F 9 26+3^odds 9 26*(27*u) :=
    (S 9 26 (27*u)).2.2
  have hz : F 9 (11+2^9*(9*u))=F 9 11+3^odds 9 11*(9*u) :=
    (S 9 11 (9*u)).2.2
  rw [show F 9 26=2 by decide,show odds 9 26=3 by decide] at hy
  rw [show F 9 11=2 by decide,show odds 9 11=4 by decide] at hz
  rw [show 27*(512*u+1)-1=26+2^9*(27*u) by omega,
      show 9*(512*u+1)+2=11+2^9*(9*u) by omega,hy,hz]
  omega

theorem high_anchor (u : ℕ) : F 9 (27*(512*u+1)-1)=F 9 (9*(512*u+1)+2) :=
  high_anchor_of Coverage.shift u

theorem high_alternate_of (S : type_of% @Coverage.shift) {u : ℕ} (hu : u%2=1) :
    F 9 (27*(256*u+1)-1)=F 1 (3*(27*u)) ∧
    F 9 (256*u+1)=F 1 (27*u) ∧ 2<F 1 (27*u) := by
  have hy : F 8 (26+2^8*(27*u))=F 8 26+3^odds 8 26*(27*u) :=
    (S 8 26 (27*u)).2.2
  have hz : F 8 (1+2^8*u)=F 8 1+3^odds 8 1*u :=
    (S 8 1 u).2.2
  rw [show F 8 26=1 by decide,show odds 8 26=2 by decide] at hy
  rw [show F 8 1=1 by decide,show odds 8 1=4 by decide] at hz
  rw [show 9=8+1 by decide,addF 8 1,addF 8 1,
      show 27*(256*u+1)-1=26+2^8*(27*u) by omega,hy,
      show 256*u+1=1+2^8*u by omega,hz]
  change T _=T _ ∧ T _=T _ ∧ 2<T _
  unfold T
  split_ifs <;> omega

theorem high_alternate {u : ℕ} (hu : u%2=1) :
    F 9 (27*(256*u+1)-1)=F 1 (3*(27*u)) ∧
    F 9 (256*u+1)=F 1 (27*u) ∧ 2<F 1 (27*u) :=
  high_alternate_of Coverage.shift hu

theorem high_third_of (A : type_of% @high_expose) (B : type_of% @high_half)
    (C : type_of% @high_anchor) (D : type_of% @high_alternate)
    (R : type_of% @meter_ratio_price) (Q : type_of% @high_term)
    {x v g L d t : ℕ} (p : Meter x v g L) (hd : d%256=1)
    (hx : RollHit x (2^3*d-1)) (ht : F t (2^3*d)=1) :
    L+3≤t ∧ (d%512≠1 → L+11≤t) := by
  have ha : RollHit x (27*d-1) := A (by omega : 0<d) hx
  have hh : F 3 (2^3*d)=d := B _ _
  by_cases he : d%512=1
  · have h₀ : 3≤t := by
      by_contra! h
      have := Q _ _ ht
      interval_cases t <;> omega
    have hl : F (t-3) d=1 := by rw [←hh,←addF,Nat.add_sub_of_le h₀,ht]
    have hu : RollHit x (9*d+2) := by
      refine ha.trans ⟨9,9,?_⟩
      rw [show d=512*(d/512)+1 by omega]
      exact C _
    have := p.first (w:=d) (Or.inl ⟨hu,rfl⟩) hl
    exact ⟨by omega,by omega⟩
  let u := d/256
  have hq : d=256*u+1 ∧ u%2=1 := by unfold u;omega
  obtain ⟨hy,hz,hh'⟩ := D hq.2
  rw [←hq.1] at hy hz
  have hu : RollHit x (3*(27*u)) := ha.trans ⟨9,1,hy⟩
  have hr : F 12 (2^3*d)=F 1 (27*u) := by rw [show 12=3+9 by decide,addF 3 9,hh,hz]
  have hs : 12≤t := by
    by_contra! hs
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hs.le
    rw [hk,addF,ht] at hr
    have hq' : F k 1=1 ∨ F k 1=2 := Coverage.one_small k
    omega
  have hl : F (1+(t-12)) (27*u)=1 := by
    rw [addF,←hr,←addF,Nat.add_sub_of_le hs,ht]
  have := (R p (Or.inl ⟨hu,hl⟩)).1
  exact ⟨by omega,by omega⟩

theorem high_third {x v g L d t : ℕ} (p : Meter x v g L) (hd : d%256=1)
    (hx : RollHit x (2^3*d-1)) (ht : F t (2^3*d)=1) :
    L+3≤t ∧ (d%512≠1 → L+11≤t) :=
  high_third_of high_expose high_half high_anchor high_alternate meter_ratio_price high_term p hd hx ht

end
end Coverage.CoprimeAttack.FlankHigh

