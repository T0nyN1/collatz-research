import Coverage.CrossScale
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def CrossUp (x L A i : ℕ) : Prop := 2^A*crossZ x i < crossZ x (i+L)
def CrossFall (x L A i : ℕ) : Prop := crossZ x (i+L) < 2^A*crossZ x i
def CrossSwap (x L A i : ℕ) : Prop := CrossUp x L A i ∧ CrossFall x L A (i+1)

theorem cross_sign {x p q L A : ℕ} (c : CrossScaleData x p q) (hq : 0 < q)
    (h : q*A=p*L) (j : ℕ) :
    (∃ k, CrossUp x L A (j+k)) ∧ (∃ k, CrossFall x L A (j+k)) ∨
    ∃ i, 2^A*crossZ x i=crossZ x (i+L) := by
  have hh : crossZ x (j+q*L)=2^(q*A)*crossZ x j := by
    rw [mul_comm q L,c.lap,h,mul_comm L p]
  by_cases he : ∃ i, 2^A*crossZ x i=crossZ x (i+L)
  · exact Or.inr he
  push Not at he
  left
  constructor
  · by_contra! hn
    have ht (n : ℕ) (np : 0<n) : crossZ x (j+n*L) < 2^(n*A)*crossZ x j := by
      induction n with
      | zero => omega
      | succ n ih =>
        rw [Nat.succ_mul,←add_assoc,Nat.succ_mul,add_comm (n*A),pow_add,mul_assoc]
        apply lt_of_lt_of_le (lt_of_le_of_ne (le_of_not_gt (hn (n*L))) (he _).symm)
        apply Nat.mul_le_mul_left
        rcases n.eq_zero_or_pos with hn|hn
        · simp [hn]
        exact (ih hn).le
    exact (ht q hq).ne hh
  by_contra! hn
  have ht (n : ℕ) (np : 0<n) : 2^(n*A)*crossZ x j < crossZ x (j+n*L) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Nat.succ_mul,add_comm (n*A),pow_add,mul_assoc,Nat.succ_mul,←add_assoc]
      apply lt_of_le_of_lt _ (lt_of_le_of_ne (le_of_not_gt (hn (n*L))) (he _))
      apply Nat.mul_le_mul_left
      rcases n.eq_zero_or_pos with hn|hn
      · simp [hn]
      exact (ih hn).le
  exact (ht q hq).ne hh.symm

theorem cross_flip_of (D : type_of% @cross_scale)
    {x p q L A : ℕ} (l : ArcLoop x p q) (hL : 0<L) (hl : L<q) (h : q*A=p*L) :
    ∃ i, CrossSwap x L A i := by
  have c := D l
  have hs (j : ℕ) := (cross_sign c (by omega) h j).resolve_right
    (fun ⟨i,he⟩ => c.sep i L A hL hl he)
  obtain ⟨a,ha⟩ := (hs 0).1
  rw [zero_add] at ha
  obtain ⟨b,hb⟩ := (hs a).2
  by_contra! hn
  have ht (n : ℕ) : CrossUp x L A (a+n) := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      exact lt_of_le_of_ne (le_of_not_gt fun hf => hn (a+n) ⟨ih,hf⟩) (c.sep _ L A hL hl)
  exact (ht b).not_gt hb

theorem cross_flip {x p q L A : ℕ} (l : ArcLoop x p q) (hL : 0<L)
    (hl : L<q) (h : q*A=p*L) : ∃ i, CrossSwap x L A i :=
  cross_flip_of cross_scale l hL hl h
end
end Coverage.Direct
