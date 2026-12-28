import Coverage.TrioRollSeed

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- Minimize within the actual component, so the reference start never changes. -/
structure RollBase (x m : ℕ) : Prop where
  hit : RollHit x (9*m+2)
  least : ∀ w, RollHit x (9*w+2) → m≤w

theorem roll_base_of (Arg0 : type_of% @roll_seed) {x : ℕ} (hx : 0<x) : ∃ m, RollBase x m := by
  classical
  obtain ⟨v,_,hv⟩ := Arg0 hx
  have ex : ∃ w, RollHit x (9*w+2) := ⟨v,hv⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩

theorem roll_base {x : ℕ} (hx : 0<x) : ∃ m, RollBase x m :=
  roll_base_of roll_seed hx

theorem RollBase.floor_of (Arg0 : type_of% @roll_seed) {x m n : ℕ} (h : RollBase x m) (hn : 0<n)
    (ha : RollHit x n) : 3*m≤n := by
  obtain ⟨w,hw,he⟩ := Arg0 hn
  have := h.least w (ha.trans he)
  omega

theorem RollBase.floor {x m n : ℕ} (h : RollBase x m) (hn : 0<n)
    (ha : RollHit x n) : 3*m≤n :=
  RollBase.floor_of roll_seed h hn ha

theorem RollBase.even_floor {x m n : ℕ} (h : RollBase x m) (hn : 0<n)
    (ha : RollHit x n) (he : n%2=0) : 6*m≤n := by
  have ht : RollHit n (n/2) := by
    refine ⟨1,0,?_⟩
    change T n=n/2
    rw [T,ite_eq_left he]
  have := h.floor (by omega : 0<n/2) (ha.trans ht)
  omega

theorem RollBase.unit_floor {x m n : ℕ} (h : RollBase x m)
    (ha : RollHit x n) (he : n%6=1) : 6*m+1≤n := by
  have ht : RollHit n (9*(n/6)+2) := by
    refine ⟨1,0,?_⟩
    change T n=9*(n/6)+2
    unfold T
    split_ifs <;> omega
  have := h.least (n/6) (ha.trans ht)
  omega

theorem RollBase.other_floor {x m n : ℕ} (h : RollBase x m)
    (ha : RollHit x n) (he : n%3=2) : 9*m+1≤2*n := by
  let a := (2*n-1)/3
  have hg : 3*a+1=2*n := by unfold a;omega
  have ht : RollHit n a := by
    refine ⟨0,1,?_⟩
    change n=T a
    unfold T
    split_ifs <;> omega
  have := h.floor (by omega : 0<a) (ha.trans ht)
  omega

theorem RollBase.source {x m : ℕ} (h : RollBase x m) : RollHit x (6*m+1) := by
  apply h.hit.trans
  refine ⟨0,1,?_⟩
  change 9*m+2=T (6*m+1)
  unfold T
  split_ifs <;> omega

theorem RollBase.odd_of (Arg0 : type_of% @roll_even) {x m : ℕ} (h : RollBase x m) (hm : 0<m) : m%2=1 := by
  by_contra! he
  obtain ⟨w,hw,hg⟩ := Arg0 hm (by omega)
  exact hw.not_ge (h.least w (h.hit.trans hg))

theorem RollBase.odd {x m : ℕ} (h : RollBase x m) (hm : 0<m) : m%2=1 :=
  RollBase.odd_of roll_even h hm

theorem RollBase.range {x m : ℕ} (h : RollBase x m) (hx : LeastBad x) :
    0<m ∧ m%2=1 ∧ 3*m≤x ∧ x≤6*m+1 ∧
    (x=6*m+1 ∨ x%6=3) ∧ (x=3*m ∨ 6*m+1<2*x) := by
  have hh : 5≤9*m+2 := bad_large (h.hit.bad hx.1)
  have hp : 0<m := by omega
  have hl := h.floor hx.1.1 (RollHit.refl x)
  have hu := hx.2 _ (h.source.bad hx.1)
  have ho : x%2=1 := by
    by_contra! he
    have ht : F 1 x=x/2 := by
      change T x=x/2
      unfold T
      split_ifs <;> omega
    have hb : Bad (x/2) := by rw [←ht];exact hx.1.along _
    have := hx.2 _ hb
    omega
  have hq : x%3≠2 := by
    intro he
    have ht : RollHit x ((2*x-1)/3) := by
      refine ⟨0,1,?_⟩
      change x=T ((2*x-1)/3)
      unfold T
      split_ifs <;> omega
    have := hx.2 _ (ht.bad hx.1)
    omega
  refine ⟨hp,h.odd hp,hl,hu,?_,by omega⟩
  by_cases he : x%6=1
  · have := h.unit_floor (RollHit.refl x) he
    exact Or.inl (by omega)
  exact Or.inr (by omega)

end
end Coverage.GcdAttack.Trio

