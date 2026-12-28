import Coverage.LowDoorFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def ThirdBound (x : ℕ) := ∀ i, arcOdd x i<3*x
def ShortOdd (b y : ℕ) : Prop := 3*b+1=2*y ∨ 3*b+1=4*y

theorem third_cut_of (B : type_of% @low_door_fork)
    {x b y z e f : ℕ} (hx : LeastBad x) (hb : Bad b)
    (hu : b<3*x) (hy : y<3*x) (hz : x≤z) (ho : y%2=1) (he : 0<e)
    (h : 2^e*y=3*b+1) (g : 2^f*z=3*y+1) : f≤2 := by
  by_contra! hn
  have hf : 8≤2^f := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 3≤f by omega)
  have hw := Nat.mul_le_mul hf hz
  have hdiv : 8 ∣ 3*y+1 := by
    rw [←g]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 3≤f by omega)) _
  obtain ⟨a,ha⟩ := hdiv
  have he' : e=1 := by
    by_contra! hl
    have hp : 4≤2^e := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 2≤e by omega)
    have := Nat.mul_le_mul_right y hp
    omega
  rw [he',pow_one] at h
  have ht : T b=y := by unfold T;split <;> omega
  have := (B hx hb (by omega) (by omega)).1
  omega

theorem third_cut {x b y z e f : ℕ} (hx : LeastBad x) (hb : Bad b)
    (hu : b<3*x) (hy : y<3*x) (hz : x≤z) (ho : y%2=1) (he : 0<e)
    (h : 2^e*y=3*b+1) (g : 2^f*z=3*y+1) : f≤2 :=
  third_cut_of low_door_fork hx hb hu hy hz ho he h g

theorem third_steps_of (C : type_of% @third_cut) (A : type_of% @arc_time)
    {x : ℕ} (hx : LeastBad x) (hb : ThirdBound x) (i : ℕ) :
    (arcLen x i=1 ∨ arcLen x i=2) ∧ ShortOdd (arcOdd x i) (arcOdd x (i+1)) := by
  have hz := hx.1.1
  have low (j : ℕ) : x≤arcOdd x j := hx.2 _ (hx.1.along _)
  obtain ⟨_,_,hp,he⟩ := A hz i
  have h : arcLen x i≤2 := by
    cases i with
    | zero =>
      have hv : arcTick x 0=0 := arc_unique hz rfl (least_odd hx)
      have hu : arcOdd x 0=x := by rw [arcOdd,hv];rfl
      by_contra! hn
      have hf : 8≤2^arcLen x 0 :=
        Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 3≤_ by omega)
      have hw := Nat.mul_le_mul hf (low 1)
      rw [hu] at he
      change 2^arcLen x 0*arcOdd x 1=3*x+1 at he
      linarith only [hw,he,hz]
    | succ k =>
      exact C hx (hx.1.along _) (hb k) (hb (k+1)) (low (k+1+1))
        (A hz (k+1)).2.1 (A hz k).2.2.1 (A hz k).2.2.2 he
  have hg : arcLen x i=1 ∨ arcLen x i=2 := by omega
  refine ⟨hg,?_⟩
  unfold ShortOdd
  rcases hg with hg|hg <;> rw [hg] at he <;> norm_num at he <;> omega

theorem third_steps {x : ℕ} (hx : LeastBad x) (hb : ThirdBound x) (i : ℕ) :
    (arcLen x i=1 ∨ arcLen x i=2) ∧ ShortOdd (arcOdd x i) (arcOdd x (i+1)) :=
  third_steps_of third_cut arc_time hx hb i

theorem third_back {a b y : ℕ} (ha : ShortOdd a y) (hb : ShortOdd b y) : a=b := by
  unfold ShortOdd at *
  omega

end
end Coverage.Direct
