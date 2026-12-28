import Coverage.CrossDate
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def CrossMove (x L A m i : ℕ) : Prop := CrossUp x L A i ∧ CrossFall x L A (i+m)

theorem cross_reverse {x p q L A i : ℕ} (c : CrossScaleData x p q)
    (hl : L ≤ q) (ha : A ≤ p) :
    (CrossFall x L A i ↔ CrossUp x (q-L) (p-A) (i+L)) ∧
    (CrossUp x L A i ↔ CrossFall x (q-L) (p-A) (i+L)) := by
  have he : crossZ x (i+q)=2^p*crossZ x i := by simpa using c.lap i 1
  unfold CrossFall CrossUp
  rw [add_assoc,Nat.add_sub_of_le hl,he]
  have h : 2^(p-A)*(2^A*crossZ x i)=2^p*crossZ x i := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel ha]
  rw [←h,Nat.mul_lt_mul_left (by positivity),Nat.mul_lt_mul_left (by positivity)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem cross_in_run {x p q L A i m : ℕ} (c : CrossScaleData x p q)
    (hl : 0<L) (hu : L<q) (hs : CrossMove x L A m i) :
    ∃ t<m, CrossSwap x L A (i+t) := by
  by_contra! hn
  have ht (n : ℕ) (hp : n≤m) : CrossUp x L A (i+n) := by
    induction n with
    | zero => exact hs.1
    | succ n ih =>
      exact lt_of_le_of_ne (le_of_not_gt fun hf => hn n hp ⟨ih (by omega),hf⟩) (c.sep _ _ _ hl hu)
  exact (ht m le_rfl).not_gt hs.2

theorem cross_run_of (S : type_of% @cross_scale) {x p q m A : ℕ} (l : ArcLoop x p q)
    (hm : 0<m) (hl : m<q) (h : q*A=p*m) :
    ∃ i, CrossMove x m A m (i+m) := by
  have c := S l
  have hq : 0<q := by omega
  obtain ⟨b,hb⟩ := ((cross_sign c hq h m).resolve_right
    (fun ⟨i,he⟩ => c.sep i m A hm hl he)).1
  rw [add_comm m b] at hb
  by_contra! hn
  have hb' (n : ℕ) : CrossUp x m A (b+m+n*m) := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      rw [Nat.succ_mul,←add_assoc]
      have he : b+m+n*m=b+n*m+m := by omega
      rw [he] at ih ⊢
      exact lt_of_le_of_ne (le_of_not_gt fun hf => hn (b+n*m) ⟨ih,hf⟩) (c.sep _ _ _ hm hl)
  have ht (n : ℕ) (hp : 0<n) : 2^(n*A)*crossZ x (b+m) < crossZ x (b+m+n*m) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Nat.succ_mul,add_comm (n*A),pow_add,mul_assoc,Nat.succ_mul,←add_assoc]
      apply lt_of_le_of_lt _ (hb' n)
      apply Nat.mul_le_mul_left
      rcases n.eq_zero_or_pos with he|he
      · simp [he]
      exact (ih he).le
  have he := ht q hq
  rw [mul_comm q m,c.lap,h,mul_comm m p] at he
  exact he.false

theorem cross_run {x p q m A : ℕ} (l : ArcLoop x p q)
    (hm : 0<m) (hl : m<q) (h : q*A=p*m) :
    ∃ i, CrossMove x m A m (i+m) :=
  cross_run_of cross_scale l hm hl h
end
end Coverage.Direct
