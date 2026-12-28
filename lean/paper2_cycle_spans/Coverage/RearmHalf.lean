import Coverage.ForkNet
import Coverage.LowCheck
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem rearm_half {n k u : ℕ} (hn : 1<n) (hu : n+1=2*(3^k*u)) :
    ∃ a, 0<a ∧ a+1=2^k*u ∧ F k a=n/2 ∧ F k (2*a+1)=n := by
  have hp : 0<u := by by_contra! h;rw [show u=0 by omega,mul_zero] at hu;omega
  have hg : 1<2^k*u := by
    cases k with
    | zero => norm_num at hu ⊢;omega
    | succ k =>
      rw [pow_succ',mul_assoc]
      have : 0<2^k*u := by positivity
      omega
  let a := 2^k*u-1
  have ha : a+1=2^k*u := by unfold a;omega
  have hh := (Guard.climb ha).1
  have hb : (2*a+1)+1=2^k*(2*u) := by rw [mul_left_comm];omega
  have he := (Guard.climb hb).1
  rw [mul_left_comm] at he
  exact ⟨a,by omega,ha,by omega,by omega⟩

theorem rearm_drop_of (A : type_of% @rearm_half) (D : type_of% @fork_net_drop)
    {x n k u i t v : ℕ} (hn : 1<n) (hi : F i x=n)
    (hu : n+1=2*(3^k*u)) (hp : 2^k*u≤x) (h : ForkSweep .S (n/2) t .M v) :
    ∃ a, 0<a ∧ a<x ∧ a+1=2^k*u ∧ F (k+t) a=v ∧ F (i+(t+1)) x=v := by
  obtain ⟨a,ha,hb,hc,_⟩ := A hn hu
  obtain ⟨_,_,ht,hv⟩ := D hn (by omega) h
  rw [addF i,hi]
  exact ⟨a,ha,by omega,hb,by rw [addF,hc,ht],hv⟩

theorem rearm_drop {x n k u i t v : ℕ} (hn : 1<n) (hi : F i x=n)
    (hu : n+1=2*(3^k*u)) (hp : 2^k*u≤x) (h : ForkSweep .S (n/2) t .M v) :
    ∃ a, 0<a ∧ a<x ∧ a+1=2^k*u ∧ F (k+t) a=v ∧ F (i+(t+1)) x=v :=
  rearm_drop_of rearm_half fork_net_drop hn hi hu hp h

theorem rearm_halt_of (S1 : type_of% @fork_sweep) {x n k a : ℕ}
    (hx : LeastBad x) (hn : Bad n) (ho : n%2=1)
    (ha : 0<a) (hl : a<x) (he : F k a=n/2) :
    ∃ L : ℕ, ∀ {t v : ℕ} {z : ForkTag}, L≤t → ¬ForkSweep .S (n/2) t z v := by
  have hh : ∃ L, F L a=1 := by
    by_contra! h
    exact hl.not_ge (hx.2 _ ⟨ha,h⟩)
  obtain ⟨L,hL⟩ := hh
  refine ⟨L,?_⟩
  intro t v z ht h
  have hi : 196608 ≤ F (t+1) n := Pay.low_floor Pay.low_check (hn.along _)
  have hu : F t (n/2)≤2 := by
    obtain ⟨u,hk⟩ := Nat.exists_eq_add_of_le (show L≤k+t by omega)
    rw [←he,←addF,hk,addF L u,hL]
    have hd : F u 1=1 ∨ F u 1=2 := Coverage.one_small u
    omega
  obtain ⟨p,hp,hq⟩ := S1 ho h
  cases z <;> cases p <;>
    simp [ForkTag.atValue,ForkTag.slope,ForkTag.offset] at hp hq <;> omega

theorem rearm_halt {x n k a : ℕ}
    (hx : LeastBad x) (hn : Bad n) (ho : n%2=1)
    (ha : 0<a) (hl : a<x) (he : F k a=n/2) :
    ∃ L : ℕ, ∀ {t v : ℕ} {z : ForkTag}, L≤t → ¬ForkSweep .S (n/2) t z v :=
  rearm_halt_of fork_sweep hx hn ho ha hl he

end
end Coverage.Direct
