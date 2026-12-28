import Coverage.RearmHalf
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
private theorem rearm_tag {v : ℕ} {z : ForkTag} (hm : z≠.M) (hv : z.outside v) :
    z=.W ∨ z=.V ∨ z=.D ∨ z=.G := by
  cases z with
  | S =>
    have a : v%2≠1 := hv ⟨.S,1,1,.S,3,2,false⟩ (by decide) rfl
    have b : v%4≠0 := hv ⟨.S,2,0,.W,1,0,false⟩ (by decide) rfl
    have c : v%4≠2 := hv ⟨.S,2,2,.M,3,2,false⟩ (by decide) rfl
    omega
  | C =>
    have a : v%2≠0 := hv ⟨.C,1,0,.S,1,0,false⟩ (by decide) rfl
    have b : v%2≠1 := hv ⟨.C,1,1,.V,1,0,true⟩ (by decide) rfl
    omega
  | M => contradiction
  | _ => simp

theorem rearm_escape_of (H : type_of% @rearm_halt) (D : type_of% @fork_net_drop)
    (C : type_of% @fork_rows_checked) {x n k a : ℕ}
    (hx : LeastBad x) (hn : Bad n) (ho : n%2=1)
    (ha : 0<a) (hl : a<x) (he : F k a=n/2) :
    ∃ t z v, ForkSweep .S (n/2) t z v ∧ (z=.W ∨ z=.V ∨ z=.D ∨ z=.G) ∧ z.outside v := by
  obtain ⟨L,hL⟩ := H hx hn ho ha hl he
  have noend {t v : ℕ} (p : ForkSweep .S (n/2) t .M v) : False := by
    obtain ⟨_,_,hp,hq⟩ := D (by have := bad_large hn;omega) ho p
    have hb : Bad (F (k+t) a) := by rw [addF,he,hp,←hq];exact hn.along _
    exact hl.not_ge (hx.2 _ (Pay.bad_back (t:=k+t) hb))
  by_contra! h
  have reach (i : ℕ) : ∃ t z v, i≤t ∧ ForkSweep .S (n/2) t z v := by
    induction i with
    | zero => exact ⟨0,.S,_,le_rfl,.empty _ _⟩
    | succ i ih =>
      obtain ⟨t,z,v,ht,p⟩ := ih
      have hz : z≠.M := by rintro rfl; exact noend p
      have hrow : ¬z.outside v := fun hv => h t z v p (rearm_tag hz hv) hv
      unfold ForkTag.outside at hrow
      push Not at hrow
      obtain ⟨r,hr,hz',hv⟩ := hrow
      have hlen := (C r hr).1
      have hq : v=r.res+2^r.len*(v/2^r.len) := by rw [←hv,Nat.mod_add_div]
      rw [←hz',hq] at p
      exact ⟨t+r.len,_,_,by omega,.append r hr _ p⟩
  obtain ⟨_,_,_,ht,p⟩ := reach L
  exact hL ht p

theorem rearm_escape {x n k a : ℕ}
    (hx : LeastBad x) (hn : Bad n) (ho : n%2=1)
    (ha : 0<a) (hl : a<x) (he : F k a=n/2) :
    ∃ t z v, ForkSweep .S (n/2) t z v ∧ (z=.W ∨ z=.V ∨ z=.D ∨ z=.G) ∧ z.outside v :=
  rearm_escape_of rearm_halt fork_net_drop fork_rows_checked hx hn ho ha hl he

theorem rearm_least_of (A : type_of% @rearm_half) (B : type_of% @rearm_escape)
    {x n k u i : ℕ} (hx : LeastBad x) (hi : F i x=n)
    (hu : n+1=2*(3^k*u)) (hp : 2^k*u≤x) :
    ∃ t z v, ForkSweep .S (n/2) t z v ∧ (z=.W ∨ z=.V ∨ z=.D ∨ z=.G) ∧ z.outside v := by
  have hn : Bad n := hi ▸ hx.1.along i
  obtain ⟨_,ha,hb,hc,_⟩ := A (by have := bad_large hn;omega) hu
  exact B hx hn (by omega) ha (by omega) hc

theorem rearm_least {x n k u i : ℕ} (hx : LeastBad x) (hi : F i x=n)
    (hu : n+1=2*(3^k*u)) (hp : 2^k*u≤x) :
    ∃ t z v, ForkSweep .S (n/2) t z v ∧ (z=.W ∨ z=.V ∨ z=.D ∨ z=.G) ∧ z.outside v :=
  rearm_least_of rearm_half rearm_escape hx hi hu hp

end
end Coverage.Direct
