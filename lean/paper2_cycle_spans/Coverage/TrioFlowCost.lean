import Coverage.TrioFlowCut

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem flow_lower {d r z w : ℕ} (hd : F 1 z=d) (ho : z%2=1)
    (hz : 1<z) (hr : FirstEven d r) (hw : F r d=4*w) :
    F (r+2) (z/2)=w := by
  have ht : F (r+1) z=4*w := by rw [add_comm r 1,addF 1 r,hd,hw]
  have hf : FirstEven z (r+1) := by
    refine ⟨by omega,?_⟩
    intro i hi
    cases i with
    | zero => exact ho
    | succ i =>
      rw [show i+1=1+i by omega,addF 1 i,hd]
      exact hr.2 i (by omega)
  rcases (first_fork hz ho hf).2 with ⟨_,he⟩|⟨he,_⟩
  · rw [addF (r+1) 2,ht] at he
    rw [show r+2=r+1+1 from rfl,he]
    change T (T (4*w))=w
    unfold T
    split_ifs <;> omega
  omega

theorem flow_reverse_price {h b d r w : ℕ}
    (hh : 0<h) (hb : b%2=1) (hd : d=(3^h*b+1)/2) (hr : FirstEven d r)
    (hw : F r d=4*w) :
    ∃ a, 0<a ∧ a+1=2^(h-1)*b ∧ F (h+r+2) a=w := by
  let z := 3^(h-1)*b
  have ho : z%2=1 := by unfold z;rw [Nat.mul_mod,hb,Nat.pow_mod];norm_num
  have ht : 3^h*b=3*z := by
    unfold z
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel hh]
  have he : F 1 z=d := by
    rw [hd,ht]
    change T z=(3*z+1)/2
    unfold T
    split_ifs <;> omega
  have hz : 1<z := by
    by_contra! hi
    have h₁ : z=1 := by omega
    have h₂ : d=2 := by omega
    have h₃ : r=0 := by
      by_contra! hg
      have ha : d%2=1 := hr.2 0 (by omega)
      omega
    rw [h₃,h₂] at hw
    change 2=4*w at hw
    omega
  have hp : 1<2^(h-1)*b := by
    cases h with
    | zero => omega
    | succ h =>
      cases h with
      | zero => simpa [z] using hz
      | succ i =>
        simp only [Nat.succ_sub_one,pow_succ' 2,mul_assoc]
        have hbp : 0<b := by omega
        have := show 0<2^i*b from by positivity
        omega
  let a := 2^(h-1)*b-1
  have ha : a+1=2^(h-1)*b := by unfold a;omega
  have hf := (Guard.climb ha).1
  change F (h-1) a+1=z at hf
  have hl : F h a=z/2 := by
    have hq : F (h-1+1) a=z/2 := by
      rw [addF (h-1) 1]
      change T (F (h-1) a)=z/2
      unfold T
      split_ifs <;> omega
    rwa [Nat.sub_add_cancel hh] at hq
  refine ⟨a,by omega,ha,?_⟩
  rw [add_assoc h r 2,addF h (r+2),hl]
  exact flow_lower he ho hz hr hw

theorem flow_reverse_from_low {x s v u h b d r w : ℕ} (hx : LeastBad x)
    (hg : RollHit x (9*v+2))
    (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 0<h) (ha : 3^s*u=4^h*b+1) (hb : b%2=1)
    (hd : d=(3^h*b+1)/2) (hr : FirstEven d r) (hw : F r d=4*w) :
    x<2^(h-1)*b := by
  obtain ⟨a,_,he,hf⟩ := flow_reverse_price hh hb hd hr hw
  have ht := (flow_reverse hs hv hu hh ha hb hd hr hw).1
  have hit : RollHit x a := hg.trans ⟨2*(s+h)+r+3,h+r+2,ht.trans hf.symm⟩
  have := hx.2 _ (hit.bad hx.1)
  omega

end
end Coverage.GcdAttack.Trio

