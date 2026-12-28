import Coverage.DropTable
namespace Coverage.Pay
open Collatz InverseBarrier

theorem part_sound {s i a : ℕ} (h : part s i = true) (hl : i ≤ a) (hu : a < i+2^s) :
    drops (4*a+3) 135 (4*a+3) = true := by
  induction s generalizing i with
  | zero =>
    have : a=i := by simp at hu; omega
    subst a;exact h
  | succ s ih =>
    rw [part,Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases h0 : a < i+2^s
    · exact ih h.1 hl h0
    exact ih h.2 (by omega) (by omega)

theorem drops_sound {x r y : ℕ} (h : drops x r y = true) :
    ∃ t ≤ r, orbit T t y < x := by
  induction r generalizing y with
  | zero => rw [drops,decide_eq_true_eq] at h;exact ⟨0,le_rfl,h⟩
  | succ r ih =>
    rw [drops,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h
    · exact ⟨0,by omega,h⟩
    obtain ⟨t,ht,hy⟩ := ih h
    exact ⟨t+1,by omega,hy⟩

theorem first_drop {x : ℕ} (hx : 1 < x) (hm : x < M) :
    ∃ t ≤ 135, orbit T t x < x := by
  by_cases he : x%2=0
  · exact ⟨1,by decide,by simp [orbit,T,he];omega⟩
  by_cases h1 : x%4=1
  · refine ⟨2,by decide,?_⟩
    change T (T x) < x
    unfold T;split_ifs <;>omega
  let a := x/4
  have ha : x=4*a+3 := by unfold a;omega
  have h : a < 49152 := by unfold M at hm; omega
  rw [ha]
  apply drops_sound
  by_cases h0 : a < 16384
  · exact part_sound first (by omega) h0
  by_cases h2 : a < 32768
  · exact part_sound second (by omega) h2
  exact part_sound third (by omega) h

theorem low_check : Checked M (135*M) := by
  have step (x : ℕ) (hx : 0 < x) (hm : x < M) : ∃ t ≤ 135*x, orbit T t x = 1 := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases h : x = 1
      · exact ⟨0,by omega,h⟩
      obtain ⟨s,hs,ha⟩ := first_drop (by omega : 1 < x) hm
      obtain ⟨t,ht,he⟩ := ih _ ha (positive_orbit hx s) (ha.trans hm)
      exact ⟨s+t,by omega,by rw [orbit_join,he]⟩
  intro x hx hm
  obtain ⟨t,ht,he⟩ := step x hx hm
  exact ⟨t,by omega,he⟩

theorem low_floor (C : type_of% @low_check) {x : ℕ} (h : Bad x) : M ≤ x := by
  by_contra! hx
  obtain ⟨t,_,he⟩ := C x h.1 hx
  exact h.2 t he

end Coverage.Pay
