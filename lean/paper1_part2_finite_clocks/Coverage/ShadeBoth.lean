import Coverage.ShadeMove
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def TwoValued (f : ℕ → ℝ) := ∀ n, f n=0 ∨ f n=1

theorem shade_both_of (M : type_of% @shade_move) :
    ∀ {s : ℝ} {f : ℕ → ℝ}, 0<s → s<1 → TwoValued f → Steady f →
      (Light s (defect f) ↔ Light s f ∨ Light s (fun n => 1-f n)) := by
  intro s f hs hu hp hf
  have hz (n : ℕ) : 0≤f n := by rcases hp n with h|h <;> rw [h] <;> norm_num
  rw [M hs hu hz hf]
  constructor
  · rintro ⟨c,hc⟩
    have hd := hc.scale 2
    rcases le_total c (1/2) with h|h
    · left
      apply hd.cut
      intro n
      rcases hp n with e|e <;> rw [e] <;> rw [abs_mul] <;>
        norm_num <;> linarith [neg_le_abs (c-1),abs_nonneg c]
    · right
      apply hd.cut
      intro n
      rcases hp n with e|e <;> rw [e] <;> rw [abs_mul] <;>
        norm_num <;> linarith [le_abs_self c,abs_nonneg (c-1)]
  rintro (ha|ha)
  · exact ⟨0,by simpa only [zero_sub,neg_one_mul] using ha.scale (-1)⟩
  · exact ⟨1,ha⟩

theorem shade_both (hs : 0<s) (hu : s<1) (hp : TwoValued f) (hf : Steady f) :
    Light s (defect f) ↔ Light s f ∨ Light s (fun n => 1-f n) :=
  shade_both_of shade_move hs hu hp hf

end
end Coverage.Shade
