import Coverage.Delays
namespace Coverage.Guard
open Collatz InverseBudget InverseOpt FirstMerge Finset

theorem geometric (L : ℕ) :
    54*(3+30*(16*(L+15)))*29^(16*(L+15))*32*21*3^L ≤ 32^(16*(L+15)) := by
  induction L with
  | zero => decide
  | succ L ih =>
    let b := 16*(L+15)
    change 54*(3+30*b)*29^b*32*21*3^L ≤ 32^b at ih
    rw [show 16*(L+1+15)=b+16 by unfold b;omega,pow_add 29,pow_add 32,pow_succ 3]
    calc
      _ = ((3+30*(b+16))*3)*(54*29^b*32*21*3^L*29^16) := by ring
      _ ≤ ((3+30*b)*4)*(54*29^b*32*21*3^L*29^16) :=
        Nat.mul_le_mul_right _ (by unfold b;omega)
      _ = (54*(3+30*b)*29^b*32*21*3^L)*(4*29^16) := by ring
      _ ≤ 32^b*32^16 := Nat.mul_le_mul ih (by decide)

theorem cost_step {L b : ℕ} (hb : 16*(L+15)≤b) :
    (3+30*(b+1))*29 ≤ (3+30*b)*32 := by linarith only [hb,Nat.zero_le L]

theorem scale_cost {L b : ℕ} (hb : 16*(L+15)≤b) :
    54*(3+30*b)*29^b*32*21*3^L ≤ 32^b := by
  induction b,hb using Nat.le_induction with
  | base => exact geometric L
  | succ b hb ih =>
    rw [pow_succ 29,pow_succ 32]
    calc
      _ = ((3+30*(b+1))*29)*(54*29^b*32*21*3^L) := by ring
      _ ≤ ((3+30*b)*32)*(54*29^b*32*21*3^L) := Nat.mul_le_mul_right _ (cost_step hb)
      _ = (54*(3+30*b)*29^b*32*21*3^L)*32 := by ring
      _ ≤ 32^b*32 := Nat.mul_le_mul_right _ ih

theorem round_scale {L b : ℕ} (hb : 16*(L+15)≤b) :
    ∃ n : ℕ, b≤n ∧ n≤3*b ∧ 32^(2*b)≤29^b*32^n ∧
      21*3^L*3^(5*b) ≤ 32^n ∧ 32^n ≤ 32*(21*3^L*3^(5*b)) := by
  have hs : 21*3^L*3^(5*b) ≤ (32:ℕ)^(3*b) := by
    rw [show 3*b=b+2*b by omega,pow_add]
    apply Nat.mul_le_mul
    · calc
        _ ≤ 32*32^L := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
        _ = 32^(L+1) := (pow_succ' _ _).symm
        _ ≤ 32^b := Nat.pow_le_pow_right (by decide) (by omega)
    · rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
  have hh : ∃ n : ℕ, 21*3^L*3^(5*b) ≤ 32^n := ⟨_,hs⟩
  have hi := Nat.find_spec hh
  have hu := Nat.find_min' hh hs
  have hm := fun m (hm : m < Nat.find hh) => Nat.find_min hh hm
  generalize Nat.find hh = n at hi hu hm
  have he : 3^(5*b) ≤ (32:ℕ)^n :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans hi
  refine ⟨n,?_,hu,?_,hi,?_⟩
  · rw [pow_mul] at he
    exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<32)).mp
      ((Nat.pow_le_pow_left (by decide : 32≤3^5) b).trans he)
  · rw [pow_mul 3] at he
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 32^2 ≤ 29*3^5) b).trans (by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ he)
  cases n with
  | zero => rw [pow_zero]; exact Nat.one_le_of_lt (by positivity)
  | succ n =>
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (lt_of_not_ge (hm n (by omega))).le

def Late (L b y : ℕ) := ∃ a < 21*3^L*3^(5*b), a≤F (5*b) a ∧ ∃ t, F t a=y

theorem late_scale_of (D : type_of% @delays) :
    ∀ {S : Finset ℕ} {L b : ℕ}, 16*(L+15)≤b →
      (∀ x ∈ S, x<21*3^L*3^(5*b) ∧ Late L b x) →
      54*S.card ≤ 3^(5*b) := by
  intro S L b hb h
  obtain ⟨n,hbn,hn,he,hi,hu⟩ := round_scale hb
  have hd := D (S:=S) hbn he (by
    intro x hx
    obtain ⟨hh,a,ha,hf⟩ := h x hx
    exact ⟨hh.trans_le hi,a,ha.trans_le hi,hf⟩)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32^b)
  calc
    _ = 54*(32^b*S.card) := by ring
    _ ≤ 54*((3+10*n)*29^b*32^n) := Nat.mul_le_mul_left _ hd
    _ ≤ 54*((3+30*b)*29^b*(32*(21*3^L*3^(5*b)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hu)
    _ = (54*(3+30*b)*29^b*32*21*3^L)*3^(5*b) := by ring
    _ ≤ 32^b*3^(5*b) := Nat.mul_le_mul_right _ (scale_cost hb)

theorem late_scale {S : Finset ℕ} {L b : ℕ} (hb : 16*(L+15)≤b)
    (h : ∀ x ∈ S, x<21*3^L*3^(5*b) ∧ Late L b x) :
    54*S.card ≤ 3^(5*b) := late_scale_of delays hb h
end Coverage.Guard
