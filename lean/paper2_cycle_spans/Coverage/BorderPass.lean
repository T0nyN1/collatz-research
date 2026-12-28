import Coverage.BorderTwelve
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem border_pass_of (B : type_of% @meter_large) (A : type_of% @border_twelve)
    {x v g L : ℕ} (p : Meter x v g L) {i a : ℕ}
    (hi : 0 < i) (ha : 0<a) (hm : (a+1)%12≠0) :
    ¬ ((RollHit x (a+1) ∧ F i g=a) ∨ (RollHit x a ∧ F i g=a+1)) := by
  have hl : 1<L := by
    obtain ⟨_,h₀,h₁⟩ := B p.least p.side
    have ht := p.hit
    by_contra! h
    interval_cases L
    · change g=1 at ht;omega
    omega
  have ex : ∃ t, t<L ∧ F t (F i g)=1 := by
    by_cases he : i≤L
    · exact ⟨L-i,by omega,by rw [←addF,Nat.add_sub_of_le he,p.hit]⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : L ≤ i)
    rw [hk,addF,p.hit]
    have hc : F k 1=1 ∨ F k 1=2 := Coverage.one_small k
    rcases hc with hc|hc
    · exact ⟨0,by omega,hc⟩
    exact ⟨1,hl,by rw [hc];decide⟩
  obtain ⟨t,ht,he⟩ := ex
  intro h
  have q : Flank x (a+1) a t := by
    rcases h with ⟨h,e⟩|⟨h,e⟩
    · exact Or.inl ⟨h,e ▸ he⟩
    exact Or.inr ⟨h,e ▸ he⟩
  exact ht.not_ge (A p ha hm q).1

theorem border_pass {x v g L : ℕ} (p : Meter x v g L) {i a : ℕ}
    (hi : 0 < i) (ha : 0<a) (hm : (a+1)%12≠0) :
    ¬ ((RollHit x (a+1) ∧ F i g=a) ∨ (RollHit x a ∧ F i g=a+1)) :=
  border_pass_of meter_large border_twelve p hi ha hm

end
end Coverage.Direct
