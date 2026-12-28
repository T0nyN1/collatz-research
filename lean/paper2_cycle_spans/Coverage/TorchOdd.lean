import Coverage.TorchBan
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem torch_odd_of (C : type_of% @torch_cover) (B : type_of% @torch_ban) (E : type_of% @first_even)
    {x v g L : ℕ} (p : Meter x v g L) {D u : ℕ}
    (hd : 35≤D) (hv : v+1=8^D*u) (hu : u%2=1) :
    u%8≠3 ∧ ∃ z r, 9^(D+1)*u=2*z+7 ∧ FirstEven z r ∧ F r z%4=0 := by
  have hm : 9^(D+1)*u%8=u%8 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hp : 9≤9^(D+1)*u :=
    le_trans (Nat.pow_le_pow_right (by decide : 0<9) (by omega : 1≤D+1))
      (Nat.le_mul_of_pos_right _ (by omega))
  let z := (9^(D+1)*u-7)/2
  have hs : 9^(D+1)*u=2*z+7 := by unfold z;omega
  obtain ⟨r,hr⟩ := E z
  have ha := B p (C hd) hv (by omega) hs hr
  refine ⟨?_,z,r,hs,hr,ha⟩
  intro ht
  have h₀ : FirstEven z 0 := ⟨by change z%2=0;omega,by simp⟩
  have hb := B p (C hd) hv (by omega) hs h₀
  change z%4=0 at hb
  omega

theorem torch_odd {x v g L : ℕ} (p : Meter x v g L) {D u : ℕ}
    (hd : 35≤D) (hv : v+1=8^D*u) (hu : u%2=1) :
    u%8≠3 ∧ ∃ z r, 9^(D+1)*u=2*z+7 ∧ FirstEven z r ∧ F r z%4=0 :=
  torch_odd_of torch_cover torch_ban first_even p hd hv hu

end
end Coverage.Direct
