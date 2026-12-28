import Coverage.CrossLayer
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem cross_double {x m k i : ℕ} (hu : CrossUp x m k i) (hv : CrossUp x m k (i+m)) :
    CrossUp x (m+m) (k+k) i := by
  unfold CrossUp
  rw [pow_add,mul_assoc,←add_assoc]
  exact lt_trans (Nat.mul_lt_mul_of_pos_left hu (by positivity)) hv

theorem cross_double_down {x m k i : ℕ} (hu : CrossFall x m k i) (hv : CrossFall x m k (i+m)) :
    CrossFall x (m+m) (k+k) i := by
  unfold CrossFall
  rw [pow_add,mul_assoc,←add_assoc]
  exact lt_trans hv (Nat.mul_lt_mul_of_pos_left hu (by positivity))

theorem cross_neq {x p q L i : ℕ} (c : ArcClock x p q)
    (hl : 0<L) (hu : L<q) : arcOdd x (i+L)≠arcOdd x i := by
  intro h
  have hd : i+L ≡ i+0 [MOD q] := cross_distinct c (by omega) h
  have hf : L%q=0%q := Nat.ModEq.add_left_cancel (Nat.ModEq.refl i) hd
  rw [Nat.mod_eq_of_lt hu,Nat.zero_mod] at hf
  omega

theorem cross_inverse_row {x p q i t j m k : ℕ} (c : CrossScaleData x p q)
    (ht : CrossRow x p q m i t) (hm : 0<m) (hu : m<q) (ha : q*k=p*m)
    (hj : j ≡ i [MOD m]) (hd : CrossFall x m k j) (hf : CrossUp x m k (j+m)) :
    arcOdd x (j+t)=8*arcOdd x (j+t+m)+1 := by
  have hk : k ≤ p := Nat.le_of_mul_le_mul_left (ha.le.trans (by
    rw [mul_comm q p];exact Nat.mul_le_mul_left _ hu.le)) (by omega)
  have ha' : q*(p-k)=p*(q-m) := by rw [Nat.mul_sub,Nat.mul_sub,ha,mul_comm q p]
  have hr := ht (j+m) (q-m) (p-k) ((cross_phase_step _ _).trans hj)
    (by omega) (by omega) ha' ⟨(cross_reverse c hu.le hk).1.mp hd,(cross_reverse c hu.le hk).2.mp hf⟩
  rw [show j+m+t+(q-m)=j+t+q by omega,c.clocks.period _,show j+m+t=j+t+m by omega] at hr
  exact hr

theorem cross_overlap_of (S : type_of% @cross_scale)
    {x p q i t m k : ℕ} (l : ArcLoop x p q)
    (hm : 0<m) (hu : m+m<q) (ha : q*k=p*m)
    (hs : CrossMove x m k m (i+m)) (ht : CrossRow x p q m i t) : False := by
  have c := S l
  have hl : m<q := by omega
  have hi := cross_phase_step i m
  have hp : i+m+m ≡ i [MOD m] := (cross_phase_step _ m).trans hi
  have hh := ht _ m k hi hm hl ha hs
  have hn (j : ℕ) := cross_neq (i:=j) c.clocks hm hl
  have hu₀ : CrossUp x m k i := by
    apply lt_of_le_of_ne _ (c.sep _ _ _ hm hl)
    apply le_of_not_gt
    intro hv
    have he := cross_inverse_row c ht hm hl ha (Nat.ModEq.refl i) hv hs.1
    rw [show i+t+m=i+m+t by omega] at he
    apply cross_neq (i:=i+t) c.clocks (by omega) hu
    rw [show i+t+(m+m)=i+m+t+m by omega]
    omega
  have hal : q*(k+k)=p*(m+m) := by rw [mul_add,ha,mul_add]
  have hmk : 0<m+m := by omega
  have hu₁ : CrossUp x (m+m) (k+k) (i+m) := by
    apply lt_of_le_of_ne _ (c.sep _ _ _ hmk hu)
    apply le_of_not_gt
    intro hv
    have he := ht _ _ _ (Nat.ModEq.refl i) hmk hu hal ⟨cross_double hu₀ hs.1,hv⟩
    rw [show i+t+(m+m)=i+m+t+m by omega] at he
    apply hn (i+t)
    rw [show i+t+m=i+m+t by omega]
    omega
  have hu₂ : CrossUp x (m+m) (k+k) (i+m+m) := by
    apply lt_of_le_of_ne _ (c.sep _ _ _ hmk hu)
    apply le_of_not_gt
    intro hv
    have he := ht _ _ _ hi hmk hu hal ⟨hu₁,hv⟩
    apply hn (i+m+t+m)
    rw [←add_assoc] at he
    omega
  have hu₃ : CrossUp x m k (i+m+m+m) := by
    apply lt_of_le_of_ne _ (c.sep _ _ _ hm hl)
    exact le_of_not_gt (fun hv => hu₂.not_gt (cross_double_down hs.2 hv))
  have he := cross_inverse_row c ht hm hl ha hp hs.2 hu₃
  rw [show i+m+m+t=i+m+t+m by omega] at he
  apply cross_neq (i:=i+m+t) c.clocks hmk hu
  rw [←add_assoc]
  omega

theorem cross_overlap {x p q i t m k : ℕ} (l : ArcLoop x p q)
    (hm : 0<m) (hu : m+m<q) (ha : q*k=p*m)
    (hs : CrossMove x m k m (i+m)) (ht : CrossRow x p q m i t) : False :=
  cross_overlap_of cross_scale l hm hu ha hs ht
end
end Coverage.Direct
