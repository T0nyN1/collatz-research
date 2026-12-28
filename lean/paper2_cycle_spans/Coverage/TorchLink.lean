import Coverage.TorchPair
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem torch_link_of (P : type_of% @torch_pair) (C : type_of% @Coverage.Guard.climb) (Y : type_of% @seven_run)
    {v D u a c i : ℕ} (r : TorchReady D)
    (hv : v+1=8^D*u) (hu : 0<u) (ha : a+7=9^(D+1)*u)
    (hc : c+17=3*(9^(D+1)*u)) (he : F i a=F i c) (hb : 2<F i a) :
    ∃ w n, 0<n ∧ FlowAdvance v w n := by
  obtain ⟨w,j,hj,hl,hh⟩ := P r hu
  have hg := (C (show v+1=2^(3*D)*u by rw [pow_mul];exact hv)).1
  have hy := Y hv
  rw [pow_succ',mul_assoc] at ha
  rw [←hc] at hh
  have hp : 9≤3^(3*D)*u :=
    le_trans (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤3*D))
      (Nat.le_mul_of_pos_right _ hu)
  refine ⟨w,3*D-j,by omega,Or.inl ⟨⟨j+i,?_,?_⟩,⟨j,?_,?_⟩⟩⟩
  · rw [←add_assoc,show 3*D-j+j=3*D by omega,addF (3*D),addF j,
        show F (3*D) (9*v+2)=a by omega,show F j (9*w+2)=c by omega,he]
  · rw [addF j,show F j (9*w+2)=c by omega,←he];exact hb
  · rw [show 3*D-j+j=3*D by omega];omega
  omega

theorem torch_link {v D u a c i : ℕ} (r : TorchReady D)
    (hv : v+1=8^D*u) (hu : 0<u) (ha : a+7=9^(D+1)*u)
    (hc : c+17=3*(9^(D+1)*u)) (he : F i a=F i c) (hb : 2<F i a) :
    ∃ w n, 0<n ∧ FlowAdvance v w n :=
  torch_link_of torch_pair Coverage.Guard.climb seven_run r hv hu ha hc he hb

end
end Coverage.Direct
