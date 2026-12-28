import Coverage.AltCompanion
import Coverage.TrioStackGate

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- A run near the fixed point 1, lifted to the high branch. -/
theorem flow_initial {s u : ℕ} (hs : 5≤s) :
    F (2*s) (9*(4^s*u+1)+2)=3*(3^s*u)+1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hs
  have hh := (Coverage.shift 10 11 (4^i*(9*u))).2.2
  change F 10 _=F 10 11+_ at hh
  rw [show F 10 11=1 by decide,show odds 10 11=4 by decide] at hh
  rw [mul_add 2,show 2*5=10 by decide,addF 10 (2*i),
    show 9*(4^(5+i)*u+1)+2=11+2^10*(4^i*(9*u)) by rw [pow_add];ring,
    hh,show 1+3^4*(4^i*(9*u))=4^i*(729*u)+1 by ring,alternating,pow_add]
  ring

theorem flow_first {s v u : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    {i : ℕ} (hi : 0 < i) :
    F (2*s+i) (9*v+2)=F i (3^s*u) ∧ F (2*s+i) v=F i (3^s*u+1) := by
  have ho : 3^s*u%2=1 := by rw [Nat.mul_mod,hu,Nat.pow_mod];norm_num
  have hh : F 1 (3*(3^s*u)+1)=F 1 (3^s*u) := by
    change T (3*(3^s*u)+1)=T (3^s*u)
    unfold T
    split_ifs <;> omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [hv,addF (2*s),addF (2*s),flow_initial hs,alternating,addF 1 r,addF 1 r,hh]
  exact ⟨rfl,rfl⟩

theorem flow_second {s v u h c : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 0<h) (ha : 3^s*u=4^h*c+1) :
    F (2*(s+h)) (9*v+2)=3^h*c+1 ∧ F (2*(s+h)) v=3^h*c+2 := by
  obtain ⟨h₁,h₂⟩ := flow_first hs hv hu (by omega : 0<2*h)
  rw [mul_add 2,h₁,h₂,ha,alternating,show 4^h*c+1+1=4^h*c+2 by omega,alt_plus_two]
  exact ⟨rfl,rfl⟩

/-- A forward contraction. The low endpoint agrees after one more step. -/
theorem flow_forward {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 0<h) (ha : 3^s*u=4^h*(2*b)+1) (hb : b%2=1) :
    F (2*(s+h)+1) (9*v+2)=9*(3^(h-1)*b)+2 ∧
    F (2*(s+h)+1) v=3*(3^(h-1)*b)+1 ∧
    F (2*(s+h)+1+1) v=F 1 (3^(h-1)*b) := by
  obtain ⟨h₁,h₂⟩ := flow_second hs hv hu hh ha
  have ht : 3^h*(2*b)=6*(3^(h-1)*b) := by
    have hz : 3^h=3*3^(h-1) := by rw [←pow_succ',Nat.sub_add_cancel hh]
    rw [hz]
    ring
  have ho : 3^(h-1)*b%2=1 := by rw [Nat.mul_mod,hb,Nat.pow_mod];norm_num
  rw [addF (2*(s+h)+1) 1,addF (2*(s+h)) 1,addF (2*(s+h)) 1,h₁,h₂,ht]
  let w := 3^(h-1)*b
  change T (6*w+1)=9*w+2 ∧ T (6*w+2)=3*w+1 ∧ T (T (6*w+2))=T w
  change w%2=1 at ho
  constructor
  · unfold T
    split_ifs <;> omega
  unfold T
  split_ifs <;> omega

theorem flow_continue {v w n : ℕ} (hh : F n (9*v+2)=9*w+2) (hl : F (n+1) v=F 1 w)
    {t : ℕ} (ht : 0<t) :
    F (n+t) (9*v+2)=F t (9*w+2) ∧ F (n+t) v=F t w := by
  constructor
  · rw [addF n t,hh]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [←add_assoc,addF (n+1) r,hl,addF 1 r]

end
end Coverage.GcdAttack.Trio

