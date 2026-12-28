import Coverage.LowDoor
import Coverage.RearmEscape
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem low_door_fork_of (B : type_of% @first_fork) {x b : ℕ}
    (hx : LeastBad x) (hb : Bad b) (hl : b<2*x) (ho : b%4=3) :
    T b%8≠5 ∧ ∃ r, FirstEven b r ∧ F r b%4=2 ∧
      F (r+3) (2*b+1)=F (r+2) b := by
  have h₀ : 1<b := by omega
  have h₁ : b%2=1 := by omega
  have up (r : ℕ) (hr : FirstEven b r) :
      F r b%4=2 ∧ F (r+3) (2*b+1)=F (r+2) b := by
    rcases (B h₀ h₁ hr).2 with ⟨_,he⟩|he
    · have ha : Bad (F (r+1) (b/2)) := by rw [he];exact hb.along _
      have := hx.2 _ (Pay.bad_back (t:=r+1) ha)
      omega
    exact he
  constructor
  · intro h
    have h₂ : F 2 b%4=0 := by
      change T (T b)%4=0
      rw [T,ite_eq_right (by omega : ¬T b%2=0)]
      omega
    have he : FirstEven b 2 := by
      refine ⟨by omega,?_⟩
      intro i hi
      interval_cases i
      · exact h₁
      · change T b%2=1;omega
    have := (up _ he).1
    omega
  obtain ⟨r,hr⟩ := first_even b
  exact ⟨r,hr,up r hr⟩

theorem low_door_fork {x b : ℕ} (hx : LeastBad x) (hb : Bad b)
    (hl : b<2*x) (ho : b%4=3) :
    T b%8≠5 ∧ ∃ r, FirstEven b r ∧ F r b%4=2 ∧
      F (r+3) (2*b+1)=F (r+2) b :=
  low_door_fork_of first_fork hx hb hl ho

end
end Coverage.Direct
