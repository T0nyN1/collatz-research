import Coverage.AltCompanion
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem alt_middle {x k : ℕ} (hk : k%2=1)
    (ha : SpurAt x (3^3*k-1)) (hb : SpurAt x (3^5*k-1)) :
    AltVia x (3^4*k-1) := by
  have he : ∀ w : ℕ, F 2 (4*w)=w := spur_four
  have hf (w : ℕ) : F 2 (4*w+2)=3*w+2 := by
    change T (T (4*w+2))=_
    unfold T;split_ifs <;> omega
  by_cases hc : k%4=1
  · have hg : F 2 (3^4*k-1)=F 2 (3^3*k-1) := by
      rw [show 3^4*k-1=4*(81*(k/4)+20) by omega,
        show 3^3*k-1=4*(27*(k/4)+6)+2 by omega,he,hf]
      omega
    exact (AltVia.arrive ha).back ⟨2,2,hg⟩
  have hg : F 2 (3^4*k-1)=F 2 (3^5*k-1) := by
    rw [show 3^4*k-1=4*(81*(k/4)+60)+2 by omega,
      show 3^5*k-1=4*(243*(k/4)+182) by omega,hf,he]
    omega
  exact (AltVia.arrive hb).back ⟨2,2,hg⟩

end
end Coverage.Direct
