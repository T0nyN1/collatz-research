import Coverage.FlankFar
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_move {x a b t n c d : ℕ} (h : Flank x a b t)
    (ha : F n a=c) (hb : F n b=d) (hc : 2<c) (hd : 2<d) :
    n≤t ∧ Flank x c d (t-n) := by
  have step {y z : ℕ} (e : F n y=z) (hp : 2<z) (u : F t y=1) :
      n≤t ∧ F (t-n) z=1 := by
    have hn : n≤t := by
      by_contra! he
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le he.le
      rw [hl,addF,u] at e
      have hh : F l 1=1 ∨ F l 1=2 := Coverage.one_small l
      omega
    exact ⟨hn,by rw [←e,←addF,Nat.add_sub_of_le hn,u]⟩
  rcases h with ⟨h,e⟩|⟨h,e⟩
  · obtain ⟨i,j⟩ := step hb hd e
    exact ⟨i,Or.inl ⟨h.trans ⟨n,0,ha⟩,j⟩⟩
  obtain ⟨i,j⟩ := step ha hc e
  exact ⟨i,Or.inr ⟨h.trans ⟨n,0,hb⟩,j⟩⟩

end
end Coverage.Direct
