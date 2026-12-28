import Coverage.TorchWalk
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem torch_join (j t b : ℕ) :
    torchRun (j+t) b=torchRun t (torchRun j b) ∧
    torchWt (j+t) b=torchWt j b+torchWt t (torchRun j b) := by
  induction j generalizing b with
  | zero => simp [torchRun,torchWt]
  | succ j ih =>
    rw [Nat.succ_add,torchRun,torchRun,torchWt,torchWt,(ih (torchG b)).1,(ih (torchG b)).2]
    omega

structure TorchRow (D j b k : ℕ) : Prop where
  ticks : j<3*D
  shift : 2≤b
  fits : b<2^j
  low : torchRun j b=1
  high : torchRun j (9*b-2)=17
  loWt : torchWt j b+k=3*D
  hiWt : torchWt j (9*b-2)+2+k=2*D+3

def TorchReady (D : ℕ) := ∃ j b k, TorchRow D j b k

end
end Coverage.Direct
