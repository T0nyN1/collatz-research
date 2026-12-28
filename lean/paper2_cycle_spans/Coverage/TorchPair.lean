import Coverage.TorchCover
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem torch_pair_of (W : type_of% @torch_walk)
    {D u : ℕ} (r : TorchReady D) (hu : 0<u) :
    ∃ w j, j<3*D ∧ F j w+1=3^(3*D)*u ∧
       F j (9*w+2)+17=3*(9^(D+1)*u) := by
  obtain ⟨j,b,k,h⟩ := r
  let w := 2^j*(3^k*u)-b
  have hb := h.shift
  have hc := h.fits
  have hw : w+b=2^j*(3^k*u) := by
    have := Nat.le_mul_of_pos_right (2^j) (show 0<3^k*u by positivity)
    unfold w;omega
  have ht : 9*w+2+(9*b-2)=2^j*(9*(3^k*u)) := by rw [mul_left_comm (2^j),←hw];omega
  have lo := W hw
  have hi := W ht
  rw [h.low,←mul_assoc,←pow_add,h.loWt] at lo
  rw [h.high,show (9:ℕ)=3^2 by decide,←mul_assoc (3^2),←pow_add,←mul_assoc,←pow_add,
    ←add_assoc,show (3:ℕ)^2=9 by decide,h.hiWt] at hi
  refine ⟨w,j,h.ticks,lo,?_⟩
  rw [hi,show (9:ℕ)=3^2 by decide,←pow_mul,←mul_assoc,←pow_succ',
    show 2*(D+1)+1=2*D+3 by omega]

theorem torch_pair {D u : ℕ} (r : TorchReady D) (hu : 0<u) :
    ∃ w j, j<3*D ∧ F j w+1=3^(3*D)*u ∧
       F j (9*w+2)+17=3*(9^(D+1)*u) :=
  torch_pair_of torch_walk r hu

end
end Coverage.Direct
