import Coverage.TrioStackDirect

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem stack_meet_iff_of (Arg0 : type_of% @stack_fork) {x j a r : ℕ} (hx : F (j+3) x=a)
    (hy : F j (x/8)=3*a+2) (hr : FirstEven a r) :
    F (j+3+(r+2)) x=F (j+(r+2)) (x/8) ↔ F r a%4=2 := by
  rw [addF (j+3) (r+2),addF j (r+2),hx,hy]
  rcases Arg0 hr with ⟨he,_,hf⟩|⟨he,hf⟩
  · omega
  exact iff_of_true hf.symm he

theorem stack_meet_iff {x j a r : ℕ} (hx : F (j+3) x=a)
    (hy : F j (x/8)=3*a+2) (hr : FirstEven a r) :
    F (j+3+(r+2)) x=F (j+(r+2)) (x/8) ↔ F r a%4=2 :=
  stack_meet_iff_of stack_fork hx hy hr

theorem stack_meet_bare_of (Arg0 : type_of% @stack_direct_bare) (Arg1 : type_of% @stack_meet_iff) {x k d w n u t r : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (he : w=2*4^(n+2)*u) (hu : u%2=1)
    (hb : 3^n*u=128*t+79) (hr : FirstEven (81*t+50) r) :
    0<x/8 ∧ x/8<x ∧
      (F (k+2*n+r+17) x=F (k+2*n+r+14) (x/8) ↔ F r (81*t+50)%4=2) := by
  obtain ⟨ha,hg,hy,hz⟩ := Arg0 hk hx hw he hu hb
  refine ⟨ha,hg,?_⟩
  rw [show k+2*n+r+17=k+2*n+12+3+(r+2) by omega,
    show k+2*n+r+14=k+2*n+12+(r+2) by omega]
  exact Arg1 (j:=k+2*n+12) hy hz hr

theorem stack_meet_bare {x k d w n u t r : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (he : w=2*4^(n+2)*u) (hu : u%2=1)
    (hb : 3^n*u=128*t+79) (hr : FirstEven (81*t+50) r) :
    0<x/8 ∧ x/8<x ∧
      (F (k+2*n+r+17) x=F (k+2*n+r+14) (x/8) ↔ F r (81*t+50)%4=2) :=
  stack_meet_bare_of stack_direct_bare stack_meet_iff hk hx hw he hu hb hr

theorem stack_meet_offset_of (Arg0 : type_of% @stack_direct_offset) (Arg1 : type_of% @stack_meet_iff) {x k d w n u t r : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (he : w=4^(n+2)*u) (hu : 0<u)
    (hb : 3^(n+1)*u=512*t+297) (hr : FirstEven (81*t+47) r) :
    0<x/8 ∧ x/8<x ∧
      (F (k+2*n+r+18) x=F (k+2*n+r+15) (x/8) ↔ F r (81*t+47)%4=2) := by
  obtain ⟨ha,hg,hy,hz⟩ := Arg0 hk hx hw he hu hb
  refine ⟨ha,hg,?_⟩
  rw [show k+2*n+r+18=k+2*n+13+3+(r+2) by omega,
    show k+2*n+r+15=k+2*n+13+(r+2) by omega]
  exact Arg1 (j:=k+2*n+13) hy hz hr

theorem stack_meet_offset {x k d w n u t r : ℕ} (hk : 2≤k) (hx : x+1=2^(k+1)*d)
    (hw : 4*w+1=3^k*d) (he : w=4^(n+2)*u) (hu : 0<u)
    (hb : 3^(n+1)*u=512*t+297) (hr : FirstEven (81*t+47) r) :
    0<x/8 ∧ x/8<x ∧
      (F (k+2*n+r+18) x=F (k+2*n+r+15) (x/8) ↔ F r (81*t+47)%4=2) :=
  stack_meet_offset_of stack_direct_offset stack_meet_iff hk hx hw he hu hb hr

end
end Coverage.GcdAttack.Trio

