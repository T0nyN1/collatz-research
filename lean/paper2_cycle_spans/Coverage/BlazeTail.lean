import Coverage.BlazeTrim
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio
set_option exponentiation.threshold 1024

theorem blaze_tail_of (T₀ : type_of% @border_tail) (R : type_of% @first_even) (B : type_of% @border_branch) (G : type_of% @blaze_trim)
    {x v g L : ℕ} (p : Meter x v g L) {a t d : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ q u w r, 2*(4^q*u+1)=3*d+1 ∧ ¬4∣u ∧ 3^q*u+1=2*w+1 ∧
      w%2=1 ∧ FirstEven w r ∧ F r w%4=0 ∧ r<261 ∧ ¬2^261∣w+1 ∧
      4+2*q≤t ∧ Flank x (9*w+2) (3*w+2) (t-(4+2*q)) := by
  obtain ⟨q,u,hu,hq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show (3*d-1)/2≠0 by omega) 4 (by decide)
  have he : 2*(4^q*u+1)=3*d+1 := by omega
  have hc : (3^q*u+1)%2≠0 := by
    intro hl
    have := T₀ p hb hd he h hl
    omega
  let w := (3^q*u)/2
  have hw : 3^q*u+1=2*w+1 := by unfold w;omega
  have ho : w%2=1 := by
    have hh : ¬4 ∣ 3^q*u := fun ht =>
      hu (((by decide : Nat.Coprime 4 3).pow_right q).dvd_of_dvd_mul_left ht)
    omega
  obtain ⟨r,hr⟩ := R w
  obtain ⟨h₁,h₂,h₃⟩ := B p hb hd he h hw ho hr
  have hf : ¬2^261 ∣ w+1 := by
    intro hh
    have ha : 8^87 ∣ w+1 := by
      rw [show (8:ℕ)=2^3 by decide,←pow_mul]
      exact hh
    have := (G p hb hd he h hw ho).1 ha
    omega
  have hl : r<261 := by
    by_contra! hg
    exact hf (dvd_trans (pow_dvd_pow 2 hg) (odd_power w r hr.2))
  exact ⟨q,u,w,r,he,hu,hw,ho,hr,by have := hr.1;omega,hl,hf,h₁,h₂⟩

theorem blaze_tail {x v g L : ℕ} (p : Meter x v g L) {a t d : ℕ}
    (hb : a+1=4*d) (hd : d%6=3) (h : Flank x (a+1) a t) (ht : t<L) :
    ∃ q u w r, 2*(4^q*u+1)=3*d+1 ∧ ¬4∣u ∧ 3^q*u+1=2*w+1 ∧
      w%2=1 ∧ FirstEven w r ∧ F r w%4=0 ∧ r<261 ∧ ¬2^261∣w+1 ∧
      4+2*q≤t ∧ Flank x (9*w+2) (3*w+2) (t-(4+2*q)) :=
  blaze_tail_of border_tail first_even border_branch blaze_trim p hb hd h ht

end
end Coverage.Direct
