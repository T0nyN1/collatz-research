import Coverage.TrioFlowRoot

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem flow_split {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 0<h) (ha : 3^s*u=4^h*b+1) (hb : b%2=1) :
    F (2*(s+h)+1) (9*v+2)=(3^h*b+1)/2 ∧
    F (2*(s+h)+1) v=3*((3^h*b+1)/2)+2 := by
  obtain ⟨h₁,h₂⟩ := flow_second hs hv hu hh ha
  have ho : 3^h*b%2=1 := by rw [Nat.mul_mod,hb,Nat.pow_mod];norm_num
  rw [addF (2*(s+h)) 1,addF (2*(s+h)) 1,h₁,h₂]
  let t := 3^h*b
  change T (t+1)=(t+1)/2 ∧ T (t+2)=3*((t+1)/2)+2
  change t%2=1 at ho
  unfold T
  split_ifs <;> omega

theorem flow_reverse {s v u h b d r w : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 0<h) (ha : 3^s*u=4^h*b+1) (hb : b%2=1)
    (hd : d=(3^h*b+1)/2) (hr : FirstEven d r) (hw : F r d=4*w) :
    F (2*(s+h)+r+3) (9*v+2)=w ∧ F (2*(s+h)+r+3) v=9*w+2 := by
  obtain ⟨h₁,h₂⟩ := flow_split hs hv hu hh ha hb
  rw [←hd] at h₁ h₂
  have hg := (stack_fork hr).resolve_right (by intro e;have := e.1;omega)
  rw [show 2*(s+h)+r+3=2*(s+h)+1+(r+2) by omega,
    addF (2*(s+h)+1),addF (2*(s+h)+1),h₁,h₂]
  have := hg.2.1
  have := hg.2.2
  omega

theorem flow_meet {s v u h b d r w : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 0<h) (ha : 3^s*u=4^h*b+1) (hb : b%2=1)
    (hd : d=(3^h*b+1)/2) (hr : FirstEven d r) (hw : F r d=4*w+2) :
    F (2*(s+h)+r+3) (9*v+2)=3*w+2 ∧ F (2*(s+h)+r+3) v=3*w+2 := by
  obtain ⟨h₁,h₂⟩ := flow_split hs hv hu hh ha hb
  rw [←hd] at h₁ h₂
  have hg := (stack_fork hr).resolve_left (by intro e;have := e.1;omega)
  rw [show 2*(s+h)+r+3=2*(s+h)+1+(r+2) by omega,
    addF (2*(s+h)+1),addF (2*(s+h)+1),h₁,h₂,hg.2,addF r 2,hw]
  change T (T (4*w+2))=3*w+2 ∧ T (T (4*w+2))=3*w+2
  unfold T
  split_ifs <;> omega

theorem flow_alternatives {s v u h b d : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 0<h) (ha : 3^s*u=4^h*b+1) (hb : b%2=1) (hd : d=(3^h*b+1)/2) :
    ∃ r w, FirstEven d r ∧
      ((F r d=4*w ∧ F (2*(s+h)+r+3) (9*v+2)=w ∧
        F (2*(s+h)+r+3) v=9*w+2) ∨
       (F r d=4*w+2 ∧ F (2*(s+h)+r+3) (9*v+2)=3*w+2 ∧
        F (2*(s+h)+r+3) v=3*w+2)) := by
  obtain ⟨r,hr⟩ := first_even d
  have he := hr.1
  refine ⟨r,F r d/4,hr,?_⟩
  by_cases ht : F r d%4=0
  · have hw : F r d=4*(F r d/4) := by omega
    exact Or.inl ⟨hw,flow_reverse hs hv hu hh ha hb hd hr hw⟩
  have hw : F r d=4*(F r d/4)+2 := by omega
  exact Or.inr ⟨hw,flow_meet hs hv hu hh ha hb hd hr hw⟩

end
end Coverage.GcdAttack.Trio

