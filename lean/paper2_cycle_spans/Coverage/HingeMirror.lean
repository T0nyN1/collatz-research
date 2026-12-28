import Coverage.HingeBack
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem hinge_mirror {x L c a b d e : ℕ} (h : Band x L c a b d e) : Band x L c d e a b :=
  fun n {_} ht => h n (Or.symm ht)

end
end Coverage.Direct
