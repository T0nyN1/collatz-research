import Coverage.TrioFlarePrice

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


set_option exponentiation.threshold 1024 in
theorem flare_cover_of (Arg0 : type_of% @flare_adjacent) (Arg1 : type_of% @flare_zero) {x v g L d t : ℕ} (p : Meter x v g L)
    (hd : 2^263 ∣ d+1) (h : Flank x (4*d-1) (4*d) t) : L≤t := by
  obtain ⟨f,hf⟩ := hd
  have hp : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];omega : 0<2^263*f)
  have := Arg0 p h Arg1 hf hp
  omega

theorem flare_cover {x v g L d t : ℕ} (p : Meter x v g L)
    (hd : 2^263 ∣ d+1) (h : Flank x (4*d-1) (4*d) t) : L≤t :=
  flare_cover_of flare_adjacent flare_zero p hd h

set_option exponentiation.threshold 1024 in
theorem flare_strict_of (Arg0 : type_of% @flare_adjacent) (Arg1 : type_of% @flare_two) {x v g L d t : ℕ} (p : Meter x v g L)
    (hd : 2^356 ∣ d+1) (h : Flank x (4*d-1) (4*d) t) : L+2≤t := by
  obtain ⟨f,hf⟩ := hd
  have hp : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];omega : 0<2^356*f)
  have := Arg0 p h Arg1 hf hp
  omega

theorem flare_strict {x v g L d t : ℕ} (p : Meter x v g L)
    (hd : 2^356 ∣ d+1) (h : Flank x (4*d-1) (4*d) t) : L+2≤t :=
  flare_strict_of flare_adjacent flare_two p hd h

theorem flare_cover_branch_of (Arg0 : type_of% @flare_branch) (Arg1 : type_of% @flare_zero) {x v g L w t : ℕ} (p : Meter x v g L)
    (hw : 8^87 ∣ w+1) (h : Flank x (9*w+2) (3*w+2) t) : L≤t+4 := by
  obtain ⟨f,hf⟩ := hw
  have hp : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];omega : 0<8^87*f)
  have := Arg0 p h Arg1 hf hp (by decide) (by decide)
  omega

theorem flare_cover_branch {x v g L w t : ℕ} (p : Meter x v g L)
    (hw : 8^87 ∣ w+1) (h : Flank x (9*w+2) (3*w+2) t) : L≤t+4 :=
  flare_cover_branch_of flare_branch flare_zero p hw h

theorem flare_strict_branch_of (Arg0 : type_of% @flare_branch) (Arg1 : type_of% @flare_two) {x v g L w t : ℕ} (p : Meter x v g L)
    (hw : 8^118 ∣ w+1) (h : Flank x (9*w+2) (3*w+2) t) : L≤t+2 := by
  obtain ⟨f,hf⟩ := hw
  have hp : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];omega : 0<8^118*f)
  have := Arg0 p h Arg1 hf hp (by decide) (by decide)
  omega

theorem flare_strict_branch {x v g L w t : ℕ} (p : Meter x v g L)
    (hw : 8^118 ∣ w+1) (h : Flank x (9*w+2) (3*w+2) t) : L≤t+2 :=
  flare_strict_branch_of flare_branch flare_two p hw h

end
end Coverage.GcdAttack.Trio

