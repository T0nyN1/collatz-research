import Coverage.TrioFlowRoot

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem flow_adjacent {s h v u b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 2≤h) (ha : 3^(s-1)*u=4^h*b+1) :
    F (2*(s+h)) (9*v+2)=3*(3^h*b)+2 ∧ F (2*(s+h)) v=3^h*b+1 := by
  let p := 3^(s-1)*u
  have ht : 3^s*u=3*p := by
    unfold p
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤s)]
  have ho : p%2=1 := by unfold p;rw [Nat.mul_mod,hu,Nat.pow_mod];norm_num
  have hk : F (2*h) (3*p+1)=F (2*h) p := by
    have hh' : F 1 (3*p+1)=F 1 p := by
      change T (3*p+1)=T p
      unfold T
      split_ifs <;> omega
    rw [show 2*h=1+(2*h-1) by omega,addF 1,addF 1,hh']
  have he : p=4^h*b+1 := ha
  obtain ⟨h₁,h₂⟩ := flow_first hs hv hu (by omega : 0<2*h)
  rw [mul_add 2,h₁,h₂,ht,hk,he,show 3*(4^h*b+1)=4^h*(3*b)+3 by ring,
    alt_companion hh,alternating]
  constructor
  · ring
  rfl

theorem flow_adj_forward {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 2≤h) (ha : 3^(s-1)*u=4^h*b+1) (hb : b%2=1) :
    F (2*(s+h)) (9*v+2)=9*(3^(h-1)*b)+2 ∧
    F (2*(s+h)) v=3*(3^(h-1)*b)+1 ∧
    F (2*(s+h)+1) v=F 1 (3^(h-1)*b) := by
  obtain ⟨hh₁,hh₂⟩ := flow_adjacent hs hv hu hh ha
  have ht : 3^h*b=3*(3^(h-1)*b) := by
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤h)]
  have ho : 3^(h-1)*b%2=1 := by rw [Nat.mul_mod,hb,Nat.pow_mod];norm_num
  rw [addF (2*(s+h)) 1,hh₁,hh₂,ht]
  refine ⟨by ring,rfl,?_⟩
  let w := 3^(h-1)*b
  change w%2=1 at ho
  change T (3*w+1)=T w
  unfold T
  split_ifs <;> omega

theorem flow_adj_split {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1)
    (hh : 2≤h) (ha : 3^(s-1)*u=4^h*(2*b)+1) (hb : b%2=1)
    {i : ℕ} (hi : 0 < i) :
    F (2*(s+h)+1+i) (9*v+2)=F i (3^h*b) ∧
    F (2*(s+h)+1+i) v=F i (3*(3^h*b)+2) := by
  obtain ⟨h₁,h₂⟩ := flow_adjacent hs hv hu hh ha
  let z := 3^h*b
  have ho : z%2=1 := by unfold z;rw [Nat.mul_mod,hb,Nat.pow_mod];norm_num
  have he : F 1 (3*(3^h*(2*b))+2)=3*z+1 := by
    rw [mul_left_comm (3^h) 2]
    change T (3*(2*z)+2)=3*z+1
    unfold T
    split_ifs <;> omega
  have hf : F 1 (3^h*(2*b)+1)=3*z+2 := by
    rw [mul_left_comm (3^h) 2]
    change T (2*z+1)=3*z+2
    unfold T
    split_ifs <;> omega
  have hg : F 1 (3*z+1)=F 1 z := by
    change T (3*z+1)=T z
    unfold T
    split_ifs <;> omega
  rw [addF (2*(s+h)+1),addF (2*(s+h)+1),addF (2*(s+h)) 1,
    addF (2*(s+h)) 1,h₁,h₂,he,hf]
  refine ⟨?_,rfl⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [addF 1 r,addF 1 r,hg]

end
end Coverage.GcdAttack.Trio

