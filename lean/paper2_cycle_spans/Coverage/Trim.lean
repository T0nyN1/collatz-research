import Coverage.Ratio
namespace Coverage.Pay
open Collatz InverseBudget InverseBarrier Finset

/-- Distinct odd input states only. Even inputs may repeat. -/
def OddSimple (t x : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j < t → orbit T j x % 2 = 1 → orbit T i x ≠ orbit T j x

theorem oddSimple_of_simple {t x : ℕ} (h : Simple t x) : OddSimple t x :=
  fun _ _ hij hj _ he => hij.ne (h (mem_range.mpr (hij.trans hj)) (mem_range.mpr hj) he)

theorem odd_end {x t : ℕ} (hs : OddSimple (t+1) x) (ho : orbit T t x % 2=1) :
    Simple (t+1) x := by
  have hu (i j : ℕ) (h : i < j) (hj : j ≤ t) (he : orbit T i x = orbit T j x) : False := by
    have he' : orbit T (i+(t-j)) x = orbit T t x := by
      rw [orbit_join,he,←orbit_join,Nat.add_sub_of_le hj]
    exact hs _ t (by omega) (by omega) ho he'
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  exact le_antisymm (le_of_not_gt (fun h => hu _ _ h (by omega) he.symm))
    (le_of_not_gt (fun h => hu _ _ h (by omega) he))

theorem trim {t x : ℕ} (hs : OddSimple t x) :
    ∃ s ≤ t, Simple s x ∧ odds s x = odds t x ∧
      2^s * orbit T s x = 2^t * orbit T t x := by
  induction t with
  | zero => exact ⟨0,le_rfl,by simp [Simple,Set.InjOn],rfl,rfl⟩
  | succ t ih =>
    by_cases h : orbit T t x % 2=1
    · exact ⟨t+1,le_rfl,odd_end hs h,rfl,rfl⟩
    obtain ⟨s,h1,h2,h3,h4⟩ := ih (fun i j hi hj => hs i j hi (by omega))
    have he : orbit T t x % 2=0 := by omega
    have ht : 2*T (orbit T t x)=orbit T t x := by rw [T,ite_eq_left he];omega
    refine ⟨s,by omega,h2,by rw [odds,he,add_zero,h3],?_⟩
    rw [h4,orbit_succ',pow_succ,mul_assoc,ht]

theorem odd_ratio_of (R : type_of% @ratio) {t x : ℕ} (hx : 0<x) (hh : High t x)
    (hs : OddSimple t x) : 100*2^t*orbit T t x < 191*3^odds t x*x := by
  obtain ⟨s,hl,ha,hb,hc⟩ := trim hs
  have h := R hx (fun i hi => hh i (hi.trans_le hl)) ha
  rw [mul_assoc,hc,hb] at h
  rwa [mul_assoc]

theorem bad_back {x t : ℕ} (hh : Bad (orbit T t x)) : Bad x := by
  induction t with
  | zero => exact hh
  | succ t ih => rw [orbit_succ'] at hh;exact ih hh.prev

end Coverage.Pay
