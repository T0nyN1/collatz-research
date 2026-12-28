import Coverage.TrioPulseHeight

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem pulse_unit {a b : ℕ} (hc : Nat.Coprime a b) (hb : 1<b) :
    ∃ u v, a*u=b*v+1 := by
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hb
  have hh := Nat.mod_add_div (a*u) b
  exact ⟨u,a*u/b,by omega⟩

theorem pulse_congruence_of (Arg0 : type_of% @pulse_unit) {j D : ℕ} (hj : 4≤j) (hD : 2≤D) (N : ℕ) :
    ∃ m d b, N<m ∧ m%16=5 ∧ 3*m+1=2^j*d ∧ 3^(j+1)*d=2^D*b+1 ∧ b%2=1 := by
  have hc : Nat.Coprime (3^(j+1)) (2^(D+1)) :=
    (by decide : Nat.Coprime 3 2).pow _ _
  have hd : 1<2^(D+1) := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨u,v,hu⟩ := Arg0 hc hd
  let d₀ := u*(2^D+1)
  let b₀ := 2*v*(2^D+1)+1
  have ha : 3^(j+1)*d₀=2^D*b₀+1 := by
    unfold d₀ b₀
    rw [←mul_assoc,hu,pow_succ' 2]
    ring
  let q := 2^j*2^(D+1)
  have hq : Nat.Coprime q 3 := by
    unfold q
    rw [←pow_add]
    exact (by decide : Nat.Coprime 2 3).pow_left _
  obtain ⟨w,l,hw⟩ := Arg0 hq (by decide)
  let z := 2^j*d₀
  let p := (2*z+1)*w+3*(N+1)
  let m := z+(2*z+1)*l+q*(N+1)
  let d := d₀+2^(D+1)*p
  let b := b₀+2*3^(j+1)*p
  have hl : N<m := by
    have hs : 0<q := by unfold q;positivity
    have := Nat.le_mul_of_pos_left (N+1) hs
    unfold m
    omega
  have he : 3*m+1=2^j*d := by
    have ht : 2^j*d=z+q*p := by unfold d z q;ring
    rw [ht]
    unfold p m
    rw [mul_add q ((2*z+1)*w),mul_left_comm q (2*z+1),hw]
    ring
  have hm : m%16=5 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
    rw [hk,pow_add,mul_assoc,show (2:ℕ)^4=16 by decide] at he
    omega
  refine ⟨m,d,b,hl,hm,he,?_,?_⟩
  · unfold d b
    rw [mul_add,ha,pow_succ' 2 D]
    ring
  · unfold b b₀
    rw [mul_assoc 2,mul_assoc 2 (3^(j+1))]
    omega

theorem pulse_congruence {j D : ℕ} (hj : 4≤j) (hD : 2≤D) (N : ℕ) :
    ∃ m d b, N<m ∧ m%16=5 ∧ 3*m+1=2^j*d ∧ 3^(j+1)*d=2^D*b+1 ∧ b%2=1 :=
  pulse_congruence_of pulse_unit hj hD N

theorem pulse_high_family_of (Arg0 : type_of% @pulse_height) (Arg1 : type_of% @pulse_peak) (Arg2 : type_of% @pulse_plateau) (Arg3 : type_of% @pulse_drop) {h r D x d b c : ℕ} (hh : 3≤h) (hx : x+1=2^(h+r)*d)
    (hD : 4≤D) (hc : 2^D=3^h*c+1) (hb : 3^(h+r+1)*d=2^D*b+1)
    (ht : 3^(r+1)+2^D≤2^(D+r)) (hl : 2^(r+D)<3^(r+2)) :
    3^(h-1)*(x+1)≤2^h*b ∧ (∀ i, 0 < i → i≤h+r+D → x<F i x) ∧
    ∃ a, 0<a ∧ a<x ∧ F (h+r+D) x=b ∧ F h a=b := by
  have hu := Arg0 (by omega) hx hb hl
  have hp := Nat.mul_lt_mul_of_pos_right (Arg1 hh) (by omega : 0<x+1)
  have hg := Nat.lt_of_mul_lt_mul_left (hp.trans_le hu)
  exact ⟨hu,Arg2 hx (by omega) hb (by omega),Arg3 (by omega) hx (by omega) hc hb ht⟩

theorem pulse_high_family {h r D x d b c : ℕ} (hh : 3≤h) (hx : x+1=2^(h+r)*d)
    (hD : 4≤D) (hc : 2^D=3^h*c+1) (hb : 3^(h+r+1)*d=2^D*b+1)
    (ht : 3^(r+1)+2^D≤2^(D+r)) (hl : 2^(r+D)<3^(r+2)) :
    3^(h-1)*(x+1)≤2^h*b ∧ (∀ i, 0 < i → i≤h+r+D → x<F i x) ∧
    ∃ a, 0<a ∧ a<x ∧ F (h+r+D) x=b ∧ F h a=b :=
  pulse_high_family_of pulse_height pulse_peak pulse_plateau pulse_drop hh hx hD hc hb ht hl

end
end Coverage.GcdAttack.Trio

