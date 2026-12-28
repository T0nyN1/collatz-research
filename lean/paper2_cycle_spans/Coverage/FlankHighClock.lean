import Coverage.FlankHighCore

namespace Coverage.CoprimeAttack.FlankHigh
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Coverage.GcdAttack.Trio
noncomputable section


theorem high_expose_of (B : type_of% @Guard.climb)
    {x d s : ℕ} (hd : 0<d) (hx : RollHit x (2^s*d-1)) :
    RollHit x (3^s*d-1) := by
  have h₀ : 0<2^s*d := by positivity
  have he := (B (by omega : 2^s*d-1+1=2^s*d)).1
  refine hx.trans ⟨s,0,?_⟩
  change F s _=3^s*d-1
  omega

theorem high_expose {x d s : ℕ} (hd : 0<d) (hx : RollHit x (2^s*d-1)) :
    RollHit x (3^s*d-1) := high_expose_of Guard.climb hd hx

theorem high_nonzero {d i : ℕ} (hd : d%2=1) (hi : 0 < i) : F i d%3≠0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [addF i 1]
    change T (F i d)%3≠0
    by_cases he : i=0
    · subst i
      change T d%3≠0
      unfold T
      split <;> omega
    have := ih (by omega)
    unfold T
    split <;> omega

/-- No equality between the two forward clock readings is required. -/
theorem high_clock_of (A : type_of% @high_core) (B : type_of% @high_half)
    (C : type_of% @high_expose) (D : type_of% @high_nonzero)
    {x v g L d s t i j h : ℕ} (p : Meter x v g L) (hd : d%2=1)
    (hx : RollHit x (2^s*d-1)) (ht : F t (2^s*d)=1)
    (hi : 0 < i) (hu : s+i≤t ∨ 2<F i d)
    (he : F h (3^s*d-1)+1=3^j*F i d) : L+(s+i)≤t+j := by
  have ha : F (s+i) (2^s*d)=F i d := by rw [addF,B]
  have hb : s+i≤t := by
    rcases hu with e|e
    · exact e
    by_contra! hlt
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hlt.le
    rw [hk,addF,ht] at ha
    have hq : F k 1=1 ∨ F k 1=2 := Coverage.one_small k
    omega
  have hg : F (t-(s+i)) (F i d)=1 := by
    rw [←ha,←addF,Nat.add_sub_of_le hb,ht]
  have hy : RollHit x (F h (3^s*d-1)) :=
    (C (by omega : 0<d) hx).trans ⟨h,0,rfl⟩
  have := A p hy (D hd hi) he hg
  omega

theorem high_clock {x v g L d s t i j h : ℕ} (p : Meter x v g L) (hd : d%2=1)
    (hx : RollHit x (2^s*d-1)) (ht : F t (2^s*d)=1)
    (hi : 0 < i) (hu : s+i≤t ∨ 2<F i d)
    (he : F h (3^s*d-1)+1=3^j*F i d) : L+(s+i)≤t+j :=
  high_clock_of high_core high_half high_expose high_nonzero p hd hx ht hi hu he

end
end Coverage.CoprimeAttack.FlankHigh

