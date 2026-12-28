import Coverage.TrioFlareCover

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


set_option exponentiation.threshold 1024 in
set_option maxRecDepth 12288 in
set_option maxHeartbeats 3000000 in
theorem flare_four : TailRow 124 0 7 372 219982507 32 := by
  constructor <;> decide

theorem flare_wide_of (Arg0 : type_of% @flare_branch) (Arg1 : type_of% @flare_four) {x v g L w t : ℕ} (p : Meter x v g L)
    (hw : 8^124 ∣ w+1) (h : Flank x (9*w+2) (3*w+2) t) : L≤t := by
  obtain ⟨f,hf⟩ := hw
  have hp : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];omega : 0<8^124*f)
  have := Arg0 p h Arg1 hf hp (by decide) (by decide)
  omega

theorem flare_wide {x v g L w t : ℕ} (p : Meter x v g L)
    (hw : 8^124 ∣ w+1) (h : Flank x (9*w+2) (3*w+2) t) : L≤t :=
  flare_wide_of flare_branch flare_four p hw h

set_option exponentiation.threshold 1024 in
theorem flare_four_adjacent_of (Arg0 : type_of% @flare_adjacent) (Arg1 : type_of% @flare_four) {x v g L d t : ℕ} (p : Meter x v g L)
    (hd : 2^374 ∣ d+1) (h : Flank x (4*d-1) (4*d) t) : L+4≤t := by
  obtain ⟨f,hf⟩ := hd
  have hp : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];omega : 0<2^374*f)
  have := Arg0 p h Arg1 hf hp
  omega

theorem flare_four_adjacent {x v g L d t : ℕ} (p : Meter x v g L)
    (hd : 2^374 ∣ d+1) (h : Flank x (4*d-1) (4*d) t) : L+4≤t :=
  flare_four_adjacent_of flare_adjacent flare_four p hd h

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 12288 in
set_option maxHeartbeats 3000000 in
theorem flare_nine : TailRow 186 0 7 553 273525995 42 := by
  constructor <;> decide

theorem flare_gain_of (Arg0 : type_of% @flare_branch) (Arg1 : type_of% @flare_nine) {x v g L w t : ℕ} (p : Meter x v g L)
    (hw : 8^186 ∣ w+1) (h : Flank x (9*w+2) (3*w+2) t) : L+5≤t := by
  obtain ⟨f,hf⟩ := hw
  have hp : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];omega : 0<8^186*f)
  have := Arg0 p h Arg1 hf hp (by decide) (by decide)
  omega

theorem flare_gain {x v g L w t : ℕ} (p : Meter x v g L)
    (hw : 8^186 ∣ w+1) (h : Flank x (9*w+2) (3*w+2) t) : L+5≤t :=
  flare_gain_of flare_branch flare_nine p hw h

set_option exponentiation.threshold 1024 in
theorem flare_nine_adjacent_of (Arg0 : type_of% @flare_adjacent) (Arg1 : type_of% @flare_nine) {x v g L d t : ℕ} (p : Meter x v g L)
    (hd : 2^560 ∣ d+1) (h : Flank x (4*d-1) (4*d) t) : L+9≤t := by
  obtain ⟨f,hf⟩ := hd
  have hp : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];omega : 0<2^560*f)
  have := Arg0 p h Arg1 hf hp
  omega

theorem flare_nine_adjacent {x v g L d t : ℕ} (p : Meter x v g L)
    (hd : 2^560 ∣ d+1) (h : Flank x (4*d-1) (4*d) t) : L+9≤t :=
  flare_nine_adjacent_of flare_adjacent flare_nine p hd h

end
end Coverage.GcdAttack.Trio

