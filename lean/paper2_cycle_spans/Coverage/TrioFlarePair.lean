import Coverage.TrioFlareSeed

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


/-- The same explicit witness may drop an available common factor of three. -/
theorem flare_pair_of (Arg0 : type_of% @torch_walk) {D j b k s f : ℕ} (a : TailRow D 0 7 j b k) (hf : 0<f) (hs : s≤k) :
    ∃ z, z+b=2^j*(3^(k-s)*f) ∧ 0<z ∧
      F j (9*z+2)+7=3^(2*D+3-s)*f ∧ F j z+1=3^(3*D+2-s)*f := by
  let z := 2^j*(3^(k-s)*f)-b
  have hb := a.shift
  have hc := a.fits
  have hw : z+b=2^j*(3^(k-s)*f) ∧ 0<z := by
    have := Nat.le_mul_of_pos_right (2^j) (show 0<3^(k-s)*f by positivity)
    unfold z
    omega
  have ht : 9*z+2+(9*b-2)=2^j*(9*(3^(k-s)*f)) := by
    rw [mul_left_comm (2^j),←hw.1]
    omega
  have lo := Arg0 hw.1
  have hi := Arg0 ht
  have he : torchWt j b+(k-s)=3*D+2-s := by have := a.loWt;omega
  have hg : torchWt j (9*b-2)+2+(k-s)=2*D+3-s := by have := a.hiWt;omega
  rw [a.low,←mul_assoc,←pow_add,he] at lo
  rw [a.high,show (9:ℕ)=3^2 by decide,←mul_assoc (3^2),←pow_add,←mul_assoc,←pow_add,
    ←add_assoc,show (3:ℕ)^2=9 by decide,hg] at hi
  exact ⟨z,hw.1,hw.2,hi,lo⟩

theorem flare_pair {D j b k s f : ℕ} (a : TailRow D 0 7 j b k) (hf : 0<f) (hs : s≤k) :
    ∃ z, z+b=2^j*(3^(k-s)*f) ∧ 0<z ∧
      F j (9*z+2)+7=3^(2*D+3-s)*f ∧ F j z+1=3^(3*D+2-s)*f :=
  flare_pair_of torch_walk a hf hs

end
end Coverage.GcdAttack.Trio

