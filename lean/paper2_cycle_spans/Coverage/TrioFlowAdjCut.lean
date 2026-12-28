import Coverage.TrioFlowAdj

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem flow_adj_reverse {s v u h b r w : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 2≤h) (ha : 3^(s-1)*u=4^h*(2*b)+1) (hb : b%2=1)
    (hr : FirstEven (3^h*b) r) (hw : F r (3^h*b)=4*w) :
    F (2*(s+h)+r+3) (9*v+2)=w ∧ F (2*(s+h)+r+3) v=9*w+2 := by
  obtain ⟨h₁,h₂⟩ := flow_adj_split hs hv hu hh ha hb (by omega : 0<r+2)
  have hg := (stack_fork hr).resolve_right (by intro e;have := e.1;omega)
  rw [show 2*(s+h)+r+3=2*(s+h)+1+(r+2) by omega,h₁,h₂]
  have := hg.2.1
  have := hg.2.2
  omega

theorem flow_adj_meet {s v u h b r w : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 2≤h) (ha : 3^(s-1)*u=4^h*(2*b)+1) (hb : b%2=1)
    (hr : FirstEven (3^h*b) r) (hw : F r (3^h*b)=4*w+2) :
    F (2*(s+h)+r+3) (9*v+2)=3*w+2 ∧ F (2*(s+h)+r+3) v=3*w+2 := by
  obtain ⟨h₁,h₂⟩ := flow_adj_split hs hv hu hh ha hb (by omega : 0<r+2)
  have hg := (stack_fork hr).resolve_left (by intro e;have := e.1;omega)
  rw [show 2*(s+h)+r+3=2*(s+h)+1+(r+2) by omega,h₁,h₂,hg.2,addF r 2,hw]
  change T (T (4*w+2))=3*w+2 ∧ T (T (4*w+2))=3*w+2
  unfold T
  split_ifs <;> omega

theorem flow_adj_reverse_price {h b r w : ℕ} (hh : 2≤h) (hb : b%2=1)
    (hr : FirstEven (3^h*b) r) (hw : F r (3^h*b)=4*w) :
    ∃ a, 0<a ∧ a+1=2^h*b ∧ F (h+r+2) a=w := by
  have hp : 0<b := by omega
  have hl : 1<2^h*b := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hh
    rw [hi,pow_add,mul_assoc,show (2:ℕ)^2=4 by decide]
    have := show 0<2^i*b from by positivity
    omega
  have hg := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by decide : 2≤3) h)
  have ho : 3^h*b%2=1 := by rw [Nat.mul_mod,hb,Nat.pow_mod];norm_num
  let a := 2^h*b-1
  have ha : a+1=2^h*b := by unfold a;omega
  have hf := (Guard.climb ha).1
  have ht : F (h+1) a=3^h*b/2 := by
    rw [addF h 1]
    change T (F h a)=3^h*b/2
    unfold T
    split_ifs <;> omega
  rcases (first_fork (by omega : 1<3^h*b) ho hr).2 with ⟨_,he⟩|⟨he,_⟩
  · refine ⟨a,by omega,ha,?_⟩
    rw [show h+r+2=h+1+(r+1) by omega,addF (h+1) (r+1),ht,he,addF r 2,hw]
    change T (T (4*w))=w
    unfold T
    split_ifs <;> omega
  omega

theorem flow_adj_from_low {x s v u h b r w : ℕ} (hx : LeastBad x) (hg : RollHit x (9*v+2))
    (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 2≤h) (ha : 3^(s-1)*u=4^h*(2*b)+1) (hb : b%2=1)
    (hr : FirstEven (3^h*b) r) (hw : F r (3^h*b)=4*w) :
    x<2^h*b := by
  obtain ⟨a,_,he,hf⟩ := flow_adj_reverse_price hh hb hr hw
  have ht := (flow_adj_reverse hs hv hu hh ha hb hr hw).1
  have hit : RollHit x a := hg.trans ⟨2*(s+h)+r+3,h+r+2,ht.trans hf.symm⟩
  have := hx.2 _ (hit.bad hx.1)
  omega

end
end Coverage.GcdAttack.Trio

