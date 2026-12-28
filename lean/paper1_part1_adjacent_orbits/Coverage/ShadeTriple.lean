import Coverage.ShadePair
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem defect_side (hf : Steady f) (n : ℕ) :
    row f (3*n)-row f n=defect f (2*n)-turnError f (3*n) ∧
    row f (3*n+2)-row f n= -defect f (2*n+1)-defect f n-turnError f (3*n+2) := by
  constructor
  · rw [← defect_even hf n,turnError,show 2*(3*n)+1=3*(2*n)+1 by omega]
    unfold row
    ring
  · have he := defect_odd hf n
    rw [turnError,show 2*(3*n+2)+1=3*(2*n+1)+2 by omega]
    unfold defect row at *
    linarith

theorem defect_mid (hf : Steady f) (n : ℕ) :
    row f (3*n+1)-row f n= -defect f (4*n+1)-turnError f (6*n+2)-defect f (6*n+2) := by
  have he := (defect_side hf (2*n)).2
  rw [show 3*(2*n)+2=6*n+2 by omega,show 2*(2*n)+1=4*n+1 by omega] at he
  have ha := defect_even hf (3*n+1)
  rw [show 2*(3*n+1)=6*n+2 by omega] at ha
  linarith [defect_even hf n]

theorem shade_triple_of (P : type_of% @shade_space) :
    ∀ {s : ℝ} {f : ℕ → ℝ}, 0≤s → Steady f → Light s (defect f) →
      Light s (fun n => tripleAvg (row f) n-row f n) := by
  intro s f hs hf hd
  have ht := turn_light hf hd
  have h0 : Light s (fun n => row f (3*n)-row f n) := by
    simp_rw [fun n => (defect_side hf n).1]
    simpa only [Nat.add_zero] using (P hs hd (by decide : 0<2)).sub (P hs ht (by decide : 0<3))
  have h1 : Light s (fun n => row f (3*n+1)-row f n) := by
    simp_rw [defect_mid hf]
    simpa only [neg_one_mul] using ((((P hs hd (by decide : 1<4)).scale (-1)).sub
      (P hs ht (by decide : 2<6))).sub (P hs hd (by decide : 2<6)))
  have h2 : Light s (fun n => row f (3*n+2)-row f n) := by
    simp_rw [fun n => (defect_side hf n).2]
    simpa only [neg_one_mul] using ((((P hs hd (by decide : 1<2)).scale (-1)).sub hd).sub
      (P hs ht (by decide : 2<3)))
  convert ((h0.add h1).add h2).scale (1/3) using 1
  funext n
  unfold tripleAvg
  ring

theorem shade_triple (hs : 0≤s) (hf : Steady f) (hd : Light s (defect f)) :
    Light s (fun n => tripleAvg (row f) n-row f n) :=
  shade_triple_of shade_space hs hf hd

end
end Coverage.Shade
