import Coverage.TrioClockBridge

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- Both alternatives keep the direction and the price of changing it. -/
def FlowOrdered (v : ℕ) : Prop :=
  (∃ w n, 0<n ∧ 12*w<v ∧ FlowBridge (9*v+2) (9*w+2) n ∧ FlowBridge v w n) ∨
  (∃ w n a i, 0<n ∧ FlowBridge (9*v+2) w n ∧ FlowBridge v (9*w+2) n ∧
    F n (9*v+2)=w ∧ F n v=9*w+2 ∧ 0<a ∧ 16*(a+1)<v ∧ F i a=w)

theorem FlowOrdered.advance {v : ℕ} (h : FlowOrdered v) :
    ∃ w n, 0<n ∧ FlowAdvance v w n := by
  rcases h with ⟨w,n,hp,_,h₁,h₂⟩|⟨w,n,_,_,hp,h₁,h₂,_⟩
  · exact ⟨w,n,hp,Or.inl ⟨h₁,h₂⟩⟩
  · exact ⟨w,n,hp,Or.inr ⟨h₁,h₂⟩⟩

theorem flow_order_reverse {v w n a i : ℕ} (hf : ¬RollHit (9*v+2) v) (hn : 0<n) (hw : 0<w)
    (hh : F n (9*v+2)=w) (hl : F n v=9*w+2) (hp : 0<a) (ha : 16*(a+1)<v)
    (he : F i a=w) : FlowOrdered v := by
  obtain ⟨h₁,h₂⟩ := flow_advance_reverse hf hw hh hl
  exact Or.inr ⟨w,n,a,i,hn,h₁,h₂,hh,hl,hp,ha,he⟩

theorem flow_order_forward {v w n i : ℕ} (hn : 0<n) (hw : 2<w) (ho : w%2=1)
    (hl : 12*w<v) (hh : F (n+i) (9*v+2)=F i (9*w+2))
    (he : 2<F (n+i) (9*v+2)) (ht : F (n+1) v=F 1 w) : FlowOrdered v := by
  refine Or.inl ⟨w,n,hn,hl,⟨i,hh,hh ▸ he⟩,⟨1,ht,?_⟩⟩
  change 2<T w
  unfold T
  split_ifs <;> omega

theorem flow_order_head {s u : ℕ} (hs : 5≤s) (hu : u%2=1) : 81≤3^(s-1)*u := by
  have hk : 3^4≤3^(s-1) := Nat.pow_le_pow_right (by decide) (by omega)
  simpa using Nat.mul_le_mul hk (by omega : 1≤u)

theorem flow_order_even {a r : ℕ} (ha : 9≤a) (hr : FirstEven a r) : 2<F (r+2) a := by
  have hh (j : ℕ) (hj : j≤r) : a≤F j a := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have ho := hr.2 j (by omega)
      have hi := ih (by omega)
      rw [addF j 1]
      change a≤T (F j a)
      unfold T
      split_ifs <;> omega
  have := hh r le_rfl
  rw [addF r 2]
  change 2<T (T (F r a))
  unfold T
  split_ifs <;> omega

theorem flow_order_high {s v u r : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hr : FirstEven (3^s*u) r) : 2<F (2*s+(r+2)) (9*v+2) := by
  rw [(flow_first hs hv hu (by omega : 0<r+2)).1]
  apply flow_order_even _ hr
  have he := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤s)
  simpa using Nat.mul_le_mul he (by omega : 1≤u)

end
end Coverage.GcdAttack.Trio

