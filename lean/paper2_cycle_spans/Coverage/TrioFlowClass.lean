import Coverage.TrioFlowDelay
import Coverage.TrioFlowAdjGain
import Coverage.TrioFlowCost
import Coverage.TrioFlowAdjCut

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- A meeting, a delayed strict decrease, or a reversal with a small third origin. -/
def FlowOutcome (v : ℕ) : Prop :=
  (∃ t, 0<t ∧ F t (9*v+2)=F t v) ∨
  (∃ w n r c, 0<n ∧ 12*w<v ∧ FlowCharge v w 1 c 0 ∧ FlowDelay v w n r) ∨
  (∃ w n c r a i, 0<n ∧ FlowCharge v w 1 c r ∧ F n (9*v+2)=w ∧
    F n v=9*w+2 ∧ 0<a ∧ 16*(a+1)<v ∧ F i a=w)

theorem flow_head_drop {s v u : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) : 4*(3^s*u)<v := by
  have hh : 4*3^s≤4^s := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [pow_add,pow_add,←mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) k)
  rw [←mul_assoc,hv]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right u hh)

theorem flow_out_primary {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hh : 0<h) (ha : 3^s*u=4^h*b+1) (hb : b%2=1) : FlowOutcome v := by
  obtain ⟨r,w,hr,hf|ht⟩ := flow_alternatives hs hv hu hh ha hb rfl
  · obtain ⟨a,hp,he,hi⟩ := flow_reverse_price hh hb rfl hr hf.1
    have hl : 4*2^(h-1)≤4^h := by
      calc
        _ ≤ 4*4^(h-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = 4^h := by rw [←pow_succ',Nat.sub_add_cancel hh]
    have hd := flow_head_drop hs hv
    have hm : 4*(a+1)≤4^h*b := by rw [he,←mul_assoc];exact Nat.mul_le_mul_right b hl
    exact Or.inr (Or.inr ⟨w,_,_,_,a,_,by omega,flow_reverse_charge hv hh ha hb rfl hr hf.1,
      hf.2.1,hf.2.2,hp,by omega,hi⟩)
  · exact Or.inl ⟨_,by omega,ht.2.1.trans ht.2.2.symm⟩

theorem flow_out_adj_split {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hh : 2≤h) (ha : 3^(s-1)*u=4^h*(2*b)+1) (hb : b%2=1) :
    FlowOutcome v := by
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
    exact Or.inr (Or.inr ⟨w,_,_,_,a,_,by omega,flow_adj_reverse_charge hs hv ha hb hr hw,
      h₁,h₂,hp,by omega,hi⟩)
  · obtain ⟨h₁,h₂⟩ := flow_adj_meet hs hv hu hh ha hb hr hw
    exact Or.inl ⟨_,by omega,h₁.trans h₂.symm⟩

theorem flow_out_adj {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hh : 2≤h) (ha : 3^(s-1)*u=4^h*b+1) (hb : ¬4 ∣ b) :
    FlowOutcome v := by
  by_cases he : b%2=1
  · obtain ⟨h₁,_,h₃⟩ := flow_adj_forward hs hv hu hh ha he
    have hc := flow_adj_forward_charge hs hv hh ha he
    have hw : 3^(h-1)*b≤4^h*b+1 := by
      apply Nat.le_succ_of_le
      exact Nat.mul_le_mul_right b ((Nat.pow_le_pow_right (by decide : 0<3)
        (by omega : h-1≤h)).trans (Nat.pow_le_pow_left (by decide) h))
    have hl := (flow_pending_charge hs hv ha hc.1 hw).2
    exact Or.inr (Or.inl ⟨_,_,1,_,by omega,hl,hc,flow_continue h₁ h₃ (by decide : 0<1)⟩)
  · have hf : b=2*(b/2) := by omega
    rw [hf] at ha
    have hg : b/2%2=1 := by omega
    exact flow_out_adj_split hs hv hu hh ha hg

end
end Coverage.GcdAttack.Trio

