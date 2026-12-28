import Coverage.TrioClockDelay

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem flow_order_primary {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hh : 0<h) (ha : 3^s*u=4^h*b+1) (hb : b%2=1)
    (hf : ¬RollHit (9*v+2) v) : FlowOrdered v := by
  obtain ⟨r,w,hr,hg|ht⟩ := flow_alternatives hs hv hu hh ha hb rfl
  · obtain ⟨a,hp,he,hi⟩ := flow_reverse_price hh hb rfl hr hg.1
    have hl : 4*2^(h-1)≤4^h := by
      calc
        _ ≤ 4*4^(h-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = 4^h := by rw [←pow_succ',Nat.sub_add_cancel hh]
    have hd := flow_head_drop hs hv
    have hm : 4*(a+1)≤4^h*b := by rw [he,←mul_assoc];exact Nat.mul_le_mul_right b hl
    have hw := (flow_reverse_charge hv hh ha hb rfl hr hg.1).1
    exact flow_order_reverse hf (by omega) hw hg.2.1 hg.2.2 hp (by omega) hi
  · exact False.elim (hf ⟨_,_,ht.2.1.trans ht.2.2.symm⟩)

theorem flow_order_adj_split {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hh : 2≤h) (ha : 3^(s-1)*u=4^h*(2*b)+1) (hb : b%2=1)
    (hf : ¬RollHit (9*v+2) v) : FlowOrdered v := by
  obtain ⟨r,hr⟩ := first_even (3^h*b)
  let w := F r (3^h*b)/4
  rcases (show F r (3^h*b)=4*w ∨ F r (3^h*b)=4*w+2 from by
    have := hr.1;unfold w;omega) with hw|hw
  · obtain ⟨a,hp,he,hi⟩ := flow_adj_reverse_price hh hb hr hw
    obtain ⟨h₁,h₂⟩ := flow_adj_reverse hs hv hu hh ha hb hr hw
    have hl : a+1≤4^h*b := by rw [he];exact Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by decide) h)
    have hd := flow_head_drop hs hv
    have hm : 3^s*u=3*(4^h*(2*b)+1) := by
      rw [←ha,←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤s)]
    rw [mul_left_comm (4^h) 2 b] at hm
    have hg := (flow_adj_reverse_charge hs hv ha hb hr hw).1
    exact flow_order_reverse hf (by omega) hg h₁ h₂ hp (by omega) hi
  · obtain ⟨h₁,h₂⟩ := flow_adj_meet hs hv hu hh ha hb hr hw
    exact False.elim (hf ⟨_,_,h₁.trans h₂.symm⟩)

theorem flow_order_adj_of (Arg0 : type_of% @flow_order_adj_odd) (Arg1 : type_of% @flow_order_adj_split) {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hh : 2≤h) (ha : 3^(s-1)*u=4^h*b+1) (hb : ¬4 ∣ b)
    (hf : ¬RollHit (9*v+2) v) : FlowOrdered v := by
  by_cases he : b%2=1
  · exact Arg0 hs hv hu hh ha he
  · have hi : b=2*(b/2) := by omega
    rw [hi] at ha
    exact Arg1 hs hv hu hh ha (by omega) hf

theorem flow_order_adj {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hh : 2≤h) (ha : 3^(s-1)*u=4^h*b+1) (hb : ¬4 ∣ b)
    (hf : ¬RollHit (9*v+2) v) : FlowOrdered v :=
  flow_order_adj_of flow_order_adj_odd flow_order_adj_split hs hv hu hh ha hb hf

end
end Coverage.GcdAttack.Trio

