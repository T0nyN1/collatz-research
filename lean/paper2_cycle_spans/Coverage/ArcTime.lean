import Coverage.StrictGain
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def arcTick (x i : ℕ) : ℕ :=
  if h : 0 < x then Nat.find (many_odd h (i+1)) - 1 else 0
def arcOdd (x i : ℕ) := F (arcTick x i) x
def arcLen (x i : ℕ) := arcTick x (i+1) - arcTick x i

theorem arc_tick_spec {x : ℕ} (hx : 0 < x) (i : ℕ) :
    odds (arcTick x i) x = i ∧ arcOdd x i % 2 = 1 := by
  unfold arcOdd arcTick
  rw [dite_eq_left hx]
  have hh := Nat.find_spec (many_odd hx (i+1))
  generalize he : Nat.find (many_odd hx (i+1)) = k at hh ⊢
  cases k with
  | zero => simp [odds] at hh
  | succ k =>
    have hm := Nat.find_min (many_odd hx (i+1)) (show k < Nat.find _ by omega)
    change i+1 ≤ odds k x+F k x%2 at hh
    change ¬ i+1 ≤ odds k x at hm
    simp only [Nat.add_sub_cancel]
    omega

theorem arc_before {x t u : ℕ} (h : t ≤ u) : odds t x ≤ odds u x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [odds_add]
  omega

theorem arc_unique {x t i : ℕ} (hx : 0 < x) (ht : odds t x = i)
    (ho : F t x%2 = 1) : arcTick x i = t := by
  obtain ⟨hi,hy⟩ := arc_tick_spec hx i
  unfold arcOdd at hy
  rcases lt_trichotomy (arcTick x i) t with h|h|h
  · have hv : odds (arcTick x i) x + F (arcTick x i) x%2 ≤ odds t x :=
      arc_before (show arcTick x i+1 ≤ t from h)
    omega
  · exact h
  have hv : odds t x+F t x%2 ≤ odds (arcTick x i) x :=
    arc_before (show t+1 ≤ arcTick x i from h)
  omega

theorem arc_drop {x t : ℕ} (ht : odds t x=0) : 2^t * F t x=x := by
  induction t with
  | zero => simp [F]
  | succ t ih =>
    change odds t x+F t x%2=0 at ht
    have he : 2*T (F t x)=F t x := by unfold T;split <;>omega
    rw [pow_succ,mul_assoc,addF]
    change 2^t*(2*T (F t x))=x
    rw [he,ih (by omega)]

theorem arc_time {x : ℕ} (hx : 0 < x) (i : ℕ) :
    odds (arcTick x i) x=i ∧ arcOdd x i%2=1 ∧ 0 < arcLen x i ∧
    2^arcLen x i * arcOdd x (i+1) = 3*arcOdd x i+1 := by
  obtain ⟨hi,hy⟩ := arc_tick_spec hx i
  have hj := (arc_tick_spec hx (i+1)).1
  have he : arcTick x i < arcTick x (i+1) := by
    by_contra! h
    have := arc_before (x:=x) h
    omega
  refine ⟨hi,hy,by unfold arcLen;omega,?_⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show arcTick x i+1 ≤ arcTick x (i+1) from he)
  have ht : arcLen x i=n+1 := by unfold arcLen;omega
  have hu : odds (arcTick x i+1) x=i+1 := by
    change odds (arcTick x i) x + arcOdd x i%2=i+1
    rw [hi,hy]
  rw [hn,odds_add,hu] at hj
  have hd := arc_drop (show odds n (F (arcTick x i+1) x)=0 by omega)
  have hv : 2*T (arcOdd x i)=3*arcOdd x i+1 := by unfold T;split <;>omega
  rw [ht,pow_succ',mul_assoc]
  unfold arcOdd
  rw [hn,addF,hd,addF]
  exact hv
end
end Coverage.Direct
