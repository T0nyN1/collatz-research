import Coverage.ContactScale
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem contact_side_of (P : type_of% @border_pass) (S : type_of% @contact_scale) (M : type_of% @meter_large)
    {x v g L : ℕ} (p : Meter x v g L) {i j a : ℕ}
    (hi : 0 < i) (hj : 0<j)
    (h : (F i (9*v+2)=a+1 ∧ F j v=a) ∨ (F i (9*v+2)=a ∧ F j v=a+1)) :
    (a+1)%12=0 := by
  have hv := (M p.least p.side).1
  have ha : 0<a := by
    by_contra! he
    have h₁ := (S (9*v+2) i).1
    have h₂ := (S v j).1
    rcases h with ⟨hu,hl⟩|⟨hu,hl⟩
    · rw [hl,show a=0 by omega,mul_zero] at h₂;omega
    rw [hu,show a=0 by omega,mul_zero] at h₁;omega
  by_contra hm
  rcases p.side with ⟨hb,rfl⟩|⟨hb,rfl⟩ <;> rcases h with ⟨hu,hl⟩|⟨hu,hl⟩
  · exact P p hj ha hm (Or.inl ⟨hb.trans ⟨i,0,hu⟩,hl⟩)
  · exact P p hj ha hm (Or.inr ⟨hb.trans ⟨i,0,hu⟩,hl⟩)
  · exact P p hi ha hm (Or.inr ⟨hb.trans ⟨j,0,hl⟩,hu⟩)
  exact P p hi ha hm (Or.inl ⟨hb.trans ⟨j,0,hl⟩,hu⟩)

theorem contact_side {x v g L : ℕ} (p : Meter x v g L) {i j a : ℕ}
    (hi : 0 < i) (hj : 0<j)
    (h : (F i (9*v+2)=a+1 ∧ F j v=a) ∨ (F i (9*v+2)=a ∧ F j v=a+1)) :
    (a+1)%12=0 :=
  contact_side_of border_pass contact_scale meter_large p hi hj h

end
end Coverage.Direct
