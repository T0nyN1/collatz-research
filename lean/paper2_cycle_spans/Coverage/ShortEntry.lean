import Coverage.TraceOdd
namespace Coverage.Guard
open Collatz InverseBudget InverseOpt FirstMerge Finset

def span (J q : ℕ) := 16*3^J ≤ q ∧ q<17*3^J
def amp (L J : ℕ) := 2^L*3^J
def cap (L J : ℕ) := 20*amp L J

def Entry (L J d u q : ℕ) :=
  span J q ∧ ∃ a < cap L J, ∃ t ≤ J, F t a+u=2^d*(2^L*q)

theorem span_eq {J q r : ℕ} (hq : span J q) (hr : span J r) (he : q ≡ r [MOD 3^J]) :
    q=r := by
  unfold span at *
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hq.1
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hr.1
  rw [hx,hy] at he
  have h := Nat.ModEq.add_left_cancel' _ he
  rw [hx,hy,h.eq_of_lt_of_lt (by omega) (by omega)]

theorem amp_ge {L : ℕ} (J : ℕ) (hL : 0<L) : 2 ≤ amp L J := by
  calc
    2 = 2^1 := rfl
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hL
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

theorem entry_low {L J q : ℕ} (h : span J q) : 16*amp L J ≤ 2^L*q := by
  rw [amp,mul_left_comm]
  exact Nat.mul_le_mul_left _ h.1

theorem entry_high {L J q : ℕ} (h : span J q) : 2^L*q < 17*amp L J := by
  rw [amp,mul_left_comm 17]
  exact Nat.mul_lt_mul_of_pos_left h.2 (by positivity)

theorem short_entry {L J d u : ℕ} {S : Finset ℕ}
    (hL : 0<L) (hu : u ≤ 2^d) (hs : ∀ q ∈ S, Entry L J d u q) :
    9*4^d*S.card ≤ 16*3^J := by
  let z := fun q => 2^d*(2^L*q)-u
  let A := amp L J
  have hA : 2≤A := amp_ge J hL
  have spec : ∀ q ∈ S, z q+u=2^d*(2^L*q) ∧
      2^d*(16*A-1) ≤ z q ∧ ∃ a < cap L J, ∃ t≤J, F t a=z q := by
    intro q hq
    obtain ⟨h,a,ha,t,ht,he⟩ := hs q hq
    have hv : z q=F t a := by unfold z;omega
    have hc := Nat.mul_le_mul_left (2^d) (entry_low (L:=L) h)
    have hf : 16*amp L J=(16*A-1)+1 := by change 16*A=_;omega
    rw [hf,mul_add,mul_one] at hc
    exact ⟨by omega,by omega,a,ha,t,ht,hv.symm⟩
  have hin : ∀ q ∈ S, ∀ r ∈ S, z q ≡ z r [MOD 3^J] → q=r := by
    intro q hq r hr he
    have hm := he.add_right u
    rw [(spec q hq).1,(spec r hr).1,←mul_assoc,←mul_assoc,←pow_add] at hm
    exact span_eq (hs q hq).1 (hs r hr).1 (Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow J (d+L) (by decide : Nat.Coprime 3 2)) hm)
  have hy : Separate J (S.image z) := by
    intro x hx y hy he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    rw [hin q hq r hr he]
  have hcap : cap L J=20*A := rfl
  have h0 := InverseBudget.coverage (H:=2^d*(16*A-1)) (m:=cap L J)
    (by omega) hy (by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨_,h,a,ha,t,ht,he⟩ := spec q hq
      exact ⟨h,a,t,ha,(odds_time t a).trans ht,he⟩)
  rw [card_image_of_injOn (show Set.InjOn z ↑S from fun a ha b hb he =>
    hin a ha b hb (by rw [he]))] at h0
  have hh : 3*(cap L J+1) ≤ 4*(16*A-1) := by omega
  have hp : 0<(16*A-1)^2 := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = 9*((2^d*(16*A-1))^2*S.card) := by
      rw [show 4^d=(2^d)^2 by rw [←pow_mul,mul_comm,pow_mul];norm_num];ring
    _ ≤ 9*((2^d*(16*A-1)+2)^2*S.card) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ ≤ 9*((cap L J+1)^2*3^J) := Nat.mul_le_mul_left _ h0
    _ = (3*(cap L J+1))^2*3^J := by ring
    _ ≤ (4*(16*A-1))^2*3^J := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
    _ = (16*A-1)^2*(16*3^J) := by ring

end Coverage.Guard
