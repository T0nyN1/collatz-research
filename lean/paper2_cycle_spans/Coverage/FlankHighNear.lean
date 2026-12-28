import Coverage.FlankHighPower

namespace Coverage.CoprimeAttack.FlankHigh
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Coverage.GcdAttack.Trio
noncomputable section


theorem high_gap {r a : ℕ} (hr : 2*a+1≤r) : 2^(r+a)*4≤3^(r+1) := by
  induction a generalizing r with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤r by omega)
    have hh : (2:ℕ)^n≤3^n := Nat.pow_le_pow_left (by decide) _
    simp only [add_zero,pow_add]
    omega
  | succ a ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤r by omega)
    have hh := ih (by omega : 2*a+1≤n)
    rw [show 2+n+(a+1)=n+a+3 by omega,show 2+n+1=n+1+2 by omega,
        pow_add 2 (n+a),pow_add 3 (n+1)]
    omega

/-- Any verified core is cheap enough after sufficiently many factors of three. -/
theorem high_near_of (A : type_of% @high_weight) (B : type_of% @high_odd_term)
    (C : type_of% @high_gap)
    {x v g L s d t r u k a e : ℕ} (p : Meter x v g L)
    (hx : RollHit x (2^s*d-1)) (ht : F t (2^s*d)=1)
    (ho : d%2=1) (hd : d=3^r*u) (hr : 2*(a+e)+1≤r)
    (hm : u%3≠0) (hk : F k u=1) (hc : 2^k≤2^a*(4*u)) : L+e≤t := by
  have hd0 : 3≤d := by
    rw [hd]
    have hl : 3^1≤3^r := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul hl (by omega : 1≤u)
  obtain ⟨hs,hb⟩ := B ho (by omega : 1<d) ht
  have hp : 2^(r+k+e)≤2^(t-s) := by
    calc
      2^(r+k+e) = 2^(r+e)*2^k := by rw [←pow_add];congr 1;omega
      _ ≤ 2^(r+e)*(2^a*(4*u)) := Nat.mul_le_mul_left _ hc
      _ = 2^(r+(a+e))*4*u := by simp only [pow_add];ring
      _ ≤ 3^(r+1)*u := Nat.mul_le_mul_right _ (C hr)
      _ ≤ 2^(t-s) := by rw [pow_succ',mul_assoc,←hd];omega
  have hj := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hp
  have := A p hx hd hm hk
  omega

theorem high_near {x v g L s d t r u k a e : ℕ} (p : Meter x v g L)
    (hx : RollHit x (2^s*d-1)) (ht : F t (2^s*d)=1)
    (ho : d%2=1) (hd : d=3^r*u) (hr : 2*(a+e)+1≤r)
    (hm : u%3≠0) (hk : F k u=1) (hc : 2^k≤2^a*(4*u)) : L+e≤t :=
  high_near_of high_weight high_odd_term high_gap p hx ht ho hd hr hm hk hc

theorem high_single_of (A : type_of% @high_near) (B : type_of% @high_half)
    {x v g L s d t r u k : ℕ} (p : Meter x v g L)
    (hx : RollHit x (2^s*d-1)) (ht : F t (2^s*d)=1)
    (ho : d%2=1) (hd : d=3^r*u) (hr : 1≤r)
    (hm : u%3≠0) (hk : u=1 ∨ 3*u+1=2^k) : L+(r-1)/2≤t := by
  have he : ∃ j : ℕ, F j u=1 ∧ 2^j≤2^0*(4*u) := by
    rcases hk with h|h
    · subst u;exact ⟨0,rfl,by decide⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ'] at h
      have ht' : F 1 u=2^k*1 := by
        change T u=_
        unfold T
        split <;> omega
      exact ⟨1+k,by rw [addF,ht',B],by rw [pow_add];omega⟩
  obtain ⟨j,hj,hk⟩ := he
  exact A p hx ht ho hd (by omega : 2*(0+(r-1)/2)+1≤r) hm hj hk

theorem high_single {x v g L s d t r u k : ℕ} (p : Meter x v g L)
    (hx : RollHit x (2^s*d-1)) (ht : F t (2^s*d)=1)
    (ho : d%2=1) (hd : d=3^r*u) (hr : 1≤r)
    (hm : u%3≠0) (hk : u=1 ∨ 3*u+1=2^k) : L+(r-1)/2≤t :=
  high_single_of high_near high_half p hx ht ho hd hr hm hk

end
end Coverage.CoprimeAttack.FlankHigh

