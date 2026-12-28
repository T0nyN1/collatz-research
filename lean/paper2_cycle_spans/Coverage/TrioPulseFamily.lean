import Coverage.TrioPulseWitness

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- Each fixed h and admissible D give a common run length for arbitrarily large roots. -/
theorem pulse_family_of (Arg0 : type_of% @pulse_multiple) (Arg1 : type_of% @pulse_cross) (Arg2 : type_of% @pulse_congruence) (Arg3 : type_of% @pulse_high_family) {h D : ℕ} (hh : 3≤h) (hD : 4≤D) (hk : 2*3^(h-1) ∣ D) :
    ∃ r, D≤r+3 ∧ 3^(r+1)+2^D≤2^(D+r) ∧ 2^(r+D)<3^(r+2) ∧
      ∀ N : ℕ, ∃ m d b a, N<m ∧ m%16=5 ∧ 3*m+1=2^(h+r)*d ∧
        3^(h+r+1)*d=2^D*b+1 ∧ b%2=1 ∧
        3^(h-1)*(3*m+1)≤2^h*b ∧ (∀ i, 0 < i → i≤h+r+D → 3*m<F i (3*m)) ∧
        0<a ∧ a<3*m ∧ F (h+r+D) (3*m)=b ∧ F h a=b := by
  obtain ⟨c,hc⟩ := Arg0 hk
  rw [Nat.sub_add_cancel (by omega : 1≤h)] at hc
  obtain ⟨r,hr,ht,hl⟩ := Arg1 hD
  refine ⟨r,hr,ht,hl,?_⟩
  intro N
  obtain ⟨m,d,b,hm,hf,hx,hb,ho⟩ := Arg2 (by omega : 4≤h+r) (by omega : 2≤D) N
  obtain ⟨hu,hg,a,ha,hi,h₁,h₂⟩ := Arg3 hh hx hD hc hb ht hl
  exact ⟨m,d,b,a,hm,hf,hx,hb,ho,hu,hg,ha,hi,h₁,h₂⟩

theorem pulse_family {h D : ℕ} (hh : 3≤h) (hD : 4≤D) (hk : 2*3^(h-1) ∣ D) :
    ∃ r, D≤r+3 ∧ 3^(r+1)+2^D≤2^(D+r) ∧ 2^(r+D)<3^(r+2) ∧
      ∀ N : ℕ, ∃ m d b a, N<m ∧ m%16=5 ∧ 3*m+1=2^(h+r)*d ∧
        3^(h+r+1)*d=2^D*b+1 ∧ b%2=1 ∧
        3^(h-1)*(3*m+1)≤2^h*b ∧ (∀ i, 0 < i → i≤h+r+D → 3*m<F i (3*m)) ∧
        0<a ∧ a<3*m ∧ F (h+r+D) (3*m)=b ∧ F h a=b :=
  pulse_family_of pulse_multiple pulse_cross pulse_congruence pulse_high_family hh hD hk

theorem pulse_scale {Q h : ℕ} (he : h=2*(Q+1)+1) : 2^h*2^Q≤3^(h-1) := by
  have hf : h+Q=3*(Q+1) := by omega
  have hg : h-1=2*(Q+1) := by omega
  rw [←pow_add,hf,hg,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem pulse_unbounded_of (Arg0 : type_of% @pulse_family) (Arg1 : type_of% @pulse_scale) (Q : ℕ) :
    ∃ h D r, h=2*(Q+1)+1 ∧ D=2*3^(h-1) ∧ D≤r+3 ∧
      ∀ N : ℕ, ∃ m d b a, N<m ∧ m%16=5 ∧ 3*m+1=2^(h+r)*d ∧
        3^(h+r+1)*d=2^D*b+1 ∧ b%2=1 ∧ 2^Q*(3*m+1)≤b ∧
        (∀ i, 0 < i → i≤h+r+D → 3*m<F i (3*m)) ∧
        0<a ∧ a<3*m ∧ F (h+r+D) (3*m)=b ∧ F h a=b := by
  let h := 2*(Q+1)+1
  let D := 2*3^(h-1)
  have hh : 3≤h := by unfold h;omega
  have hD : 4≤D := by
    have hm := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤h-1)
    norm_num at hm
    unfold D
    omega
  obtain ⟨r,hr,_,_,hf⟩ := Arg0 hh hD (dvd_refl _)
  refine ⟨h,D,r,rfl,rfl,hr,?_⟩
  intro N
  obtain ⟨m,d,b,a,hm,hc,hx,hb,ho,hu,hg,he⟩ := hf N
  have hk := Nat.mul_le_mul_right (3*m+1) (Arg1 (by rfl : h=2*(Q+1)+1))
  rw [mul_assoc] at hk
  exact ⟨m,d,b,a,hm,hc,hx,hb,ho,Nat.le_of_mul_le_mul_left (hk.trans hu) (by positivity),hg,he⟩

theorem pulse_unbounded (Q : ℕ) :
    ∃ h D r, h=2*(Q+1)+1 ∧ D=2*3^(h-1) ∧ D≤r+3 ∧
      ∀ N : ℕ, ∃ m d b a, N<m ∧ m%16=5 ∧ 3*m+1=2^(h+r)*d ∧
        3^(h+r+1)*d=2^D*b+1 ∧ b%2=1 ∧ 2^Q*(3*m+1)≤b ∧
        (∀ i, 0 < i → i≤h+r+D → 3*m<F i (3*m)) ∧
        0<a ∧ a<3*m ∧ F (h+r+D) (3*m)=b ∧ F h a=b :=
  pulse_unbounded_of pulse_family pulse_scale Q

end
end Coverage.GcdAttack.Trio

