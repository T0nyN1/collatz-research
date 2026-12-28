import Coverage.TrioTailSeed

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


theorem tail_repeat_of (Arg0 : type_of% @torch_join) (D : ℕ) :
    torchRun (3*D+4) 5=7 ∧ torchWt (3*D+4) 5=2*D+3 ∧
    torchRun (3*D+4) 4=1 ∧ torchWt (3*D+4) 4=3*D+2 := by
  induction D with
  | zero => decide
  | succ D ih =>
    have a := Arg0 (3*D+4) 3 5
    have b := Arg0 (3*D+4) 3 4
    rw [ih.1,ih.2.1,show torchRun 3 7=7 by decide,show torchWt 3 7=2 by decide] at a
    rw [ih.2.2.1,ih.2.2.2,show torchRun 3 1=1 by decide,show torchWt 3 1=3 by decide] at b
    rw [show 3*(D+1)+4=3*D+4+3 by omega]
    exact ⟨a.1,by omega,b.1,by omega⟩

theorem tail_repeat (D : ℕ) :
    torchRun (3*D+4) 5=7 ∧ torchWt (3*D+4) 5=2*D+3 ∧
    torchRun (3*D+4) 4=1 ∧ torchWt (3*D+4) 4=3*D+2 :=
  tail_repeat_of torch_join D

theorem tail_trace_of (Arg0 : type_of% @torch_walk) (Arg1 : type_of% @tail_repeat) {D d f : ℕ} (hf : 0<f) (hd : d+1=2^(3*D+2)*f) :
    F (3*D+4) (4*d-1)+7=3^(2*D+3)*f ∧ F (3*D+4) (4*d)+1=3^(3*D+2)*f := by
  have hp : 4≤2^(3*D+2)*f :=
    le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤3*D+2))
      (Nat.le_mul_of_pos_right _ hf)
  have ht : 2^(3*D+4)*f=4*(d+1) := by
    rw [hd,show 3*D+4=2+(3*D+2) by omega,pow_add,mul_assoc]
    rfl
  have hh := Arg0 (by omega : 4*d-1+5=2^(3*D+4)*f)
  have hl := Arg0 (by omega : 4*d+4=2^(3*D+4)*f)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Arg1 D
  rw [h₁,h₂] at hh
  rw [h₃,h₄] at hl
  exact ⟨hh,hl⟩

theorem tail_trace {D d f : ℕ} (hf : 0<f) (hd : d+1=2^(3*D+2)*f) :
    F (3*D+4) (4*d-1)+7=3^(2*D+3)*f ∧ F (3*D+4) (4*d)+1=3^(3*D+2)*f :=
  tail_trace_of torch_walk tail_repeat hf hd

end
end Coverage.GcdAttack.Trio
