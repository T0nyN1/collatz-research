import Coverage.TrioClockOrder

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem flow_order_up {s v u r : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hr : FirstEven (3^s*u) r) (he : F r (3^s*u)%4=2) :
    FlowOrdered v := by
  let p := 3^(s-1)*u
  have hp : 3^(s-1)*u=p := rfl
  have ha : 3^s*u=3*p := by
    rw [←hp,←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤s)]
  have hg : 81≤p := flow_order_head hs hu
  have ho : p%2=1 := by rw [←hp,Nat.mul_mod,hu,Nat.pow_mod];norm_num
  have hl := (flow_pending_charge hs hv hp (by omega : 0<p) le_rfl).2
  have hh := (flow_pending_up hs hv hu hp hr he).1
  apply flow_order_forward (by omega) (by omega) ho hl hh (flow_order_high hs hv hu hr)
  rw [(flow_first hs hv hu (by decide : 0<1)).2,ha]
  change T (3*p+1)=T p
  unfold T
  split_ifs <;> omega

theorem flow_order_down {s v u b r : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hp : 3^(s-1)*u=4*b+1) (hb : b%2=1)
    (hr : FirstEven (3^s*u) r) (he : F r (3^s*u)%4=0) :
    FlowOrdered v := by
  have ha : 3^s*u=3*(4*b+1) := by
    rw [←hp,←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤s)]
  have hg := flow_order_head hs hu
  have hl := (flow_pending_charge hs hv hp (by omega : 0<b) (by omega)).2
  have hh := (flow_pending_down hs hv hu hp hb hr he).1
  apply flow_order_forward (by omega) (by omega) hb hl hh
  · rw [show 2*s+2+r=2*s+(r+2) by omega]
    exact flow_order_high hs hv hu hr
  · rw [show 2*s+2+1=2*s+3 by omega,(flow_first hs hv hu (by decide : 0<3)).2,ha]
    change T (T (T (3*(4*b+1)+1)))=T b
    unfold T
    split_ifs <;> omega

theorem flow_order_adj_odd {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hh : 2≤h) (ha : 3^(s-1)*u=4^h*b+1) (hb : b%2=1) :
    FlowOrdered v := by
  obtain ⟨h₁,_,h₃⟩ := flow_adj_forward hs hv hu hh ha hb
  have hc := flow_adj_forward_charge hs hv hh ha hb
  have hw : 3^(h-1)*b≤4^h*b+1 := by
    apply Nat.le_succ_of_le
    exact Nat.mul_le_mul_right b ((Nat.pow_le_pow_right (by decide : 0<3)
      (by omega : h-1≤h)).trans (Nat.pow_le_pow_left (by decide) h))
  have hl := (flow_pending_charge hs hv ha hc.1 hw).2
  have hp : 2<3^(h-1)*b := by
    have hh := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤h-1)
    have := Nat.mul_le_mul hh (by omega : 1≤b)
    norm_num at this
    omega
  have ho : 3^(h-1)*b%2=1 := by rw [Nat.mul_mod,hb,Nat.pow_mod];norm_num
  apply flow_order_forward (n:=2*(s+h)) (by omega) hp ho hl (i:=0) h₁ _ h₃
  rw [add_zero,h₁]
  omega

end
end Coverage.GcdAttack.Trio

