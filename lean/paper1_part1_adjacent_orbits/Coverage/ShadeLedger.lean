import Coverage.ShadeTable
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

theorem credit_small (y : ℕ) : credit y<1048576 :=
  Nat.mod_lt _ (by decide)

theorem local_sound {d i y : ℕ} (h : batch d i=true) (hl : i≤y) (hu : y < i+2^d) :
    (credit y=0 ↔ y%3=0) ∧ 1000900*credit y≤collected y := by
  induction d generalizing i with
  | zero =>
    have e : y=i := by rw [pow_zero] at hu;omega
    subst i
    exact of_decide_eq_true h
  | succ d ih =>
    rw [batch,Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases h1 : y < i+2^d
    · exact ih h.1 hl h1
    exact ih h.2 (by omega) (by omega)

theorem shade_ledger_of (T : type_of% @shade_table) :
    ∀ y, (credit y=0 ↔ y%3=0) ∧ 1000900*credit y≤collected y := by
  have hn : ∀ z<19683, (credit z=0 ↔ z%3=0) ∧ 1000900*credit z≤collected z := by
    intro z hz
    by_cases h : z<16384
    · exact local_sound T.1 (Nat.zero_le _) h
    · exact local_sound T.2 (by omega) (by norm_num;omega)
  intro y
  have he := hn (y%19683) (Nat.mod_lt _ (by decide))
  have h0 : credit (y%19683)=credit y := by unfold credit;congr 1;omega
  have h1 : credit (2*(y%19683))=credit (2*y) := by unfold credit;congr 1;omega
  have h2 : collected (y%19683)=collected y := by
    unfold collected
    rw [h1,show y%19683%3=y%3 by omega]
    split
    · rw [show credit ((2*(y%19683)-1)/3)=credit ((2*y-1)/3) by
        unfold credit;congr 1;omega]
    · rfl
  rw [h0,h2,show y%19683%3=y%3 by omega] at he
  exact he

theorem shade_ledger (y : ℕ) :
    (credit y=0 ↔ y%3=0) ∧ 1000900*credit y≤collected y := shade_ledger_of shade_table y

end
end Coverage.Shade
