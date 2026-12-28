import Coverage.ElevenCap
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def ElevenWord (w : ℕ → ℕ) (h : ℕ) : Prop :=
  ∀ i<h, w i < 66 ∧ (3≤w i → 2 ≤ i ∧ w (i-1)<3 ∧ w (i-2)<3)

def elevenKey (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if w n<3 then 3*elevenKey w n+w n
    else 3*elevenCap n+567*elevenKey w (n-2)+189*w (n-2)+63*w (n-1)+(w n-3)
termination_by h => h

theorem eleven_sub {w : ℕ → ℕ} {k h : ℕ} (H : ElevenWord w h) (hk : k≤h) : ElevenWord w k :=
  fun i hi => H i (hi.trans_le hk)

theorem eleven_last (n : ℕ) (hn : 2≤n) :
    elevenCap (n+1)=3*elevenCap n+567*elevenCap (n-2) := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le hn
  rw [show n=k+2 by omega,show k+2-2=k by omega]
  exact elevenCap.eq_4 k

theorem eleven_key_lt {w : ℕ → ℕ} {h : ℕ} (H : ElevenWord w h) :
    elevenKey w h<elevenCap h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    cases h with
    | zero => rw [elevenKey,elevenCap];decide
    | succ n =>
      obtain ⟨ha,hb⟩ := H n (by omega)
      rw [elevenKey]
      split
      · have := ih n (by omega) (eleven_sub H (by omega))
        have hl : 3*elevenCap n≤elevenCap (n+1) := by
          by_cases hu : 2≤n
          · rw [eleven_last n hu];omega
          interval_cases n <;> decide
        omega
      next hg =>
        obtain ⟨hn,hh',hs'⟩ := hb (by omega)
        have := ih (n-2) (by omega) (eleven_sub H (by omega))
        rw [eleven_last n hn]
        omega

theorem eleven_encode {w v : ℕ → ℕ} {h : ℕ} (H : ElevenWord w h) (G : ElevenWord v h)
    (he : elevenKey w h=elevenKey v h) :
    elevenKey w h<elevenCap h ∧ ∀ i<h, w i=v i := by
  refine ⟨eleven_key_lt H,?_⟩
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    cases h with
    | zero => intro i hi;omega
    | succ n =>
      obtain ⟨ha,hb⟩ := H n (by omega)
      obtain ⟨hc,hd⟩ := G n (by omega)
      have hu := eleven_key_lt (eleven_sub H (le_of_lt (Nat.lt_succ_self n)))
      have hv := eleven_key_lt (eleven_sub G (le_of_lt (Nat.lt_succ_self n)))
      rw [elevenKey,elevenKey] at he
      intro i hi
      split_ifs at he with h₁ h₂ h₃
      · by_cases hr : i=n
        · subst i;omega
        exact ih n (by omega) (eleven_sub H (by omega)) (eleven_sub G (by omega))
          (by omega) i (by omega)
      · omega
      · omega
      obtain ⟨hn,h₄,h₅⟩ := hb (by omega)
      obtain ⟨_,h₆,h₇⟩ := hd (by omega)
      by_cases ht : i < n-2
      · exact ih (n-2) (by omega) (eleven_sub H (by omega)) (eleven_sub G (by omega))
          (by omega) i ht
      rcases (show i=n-2 ∨ i=n-1 ∨ i=n by omega) with ht|ht|ht <;>rw [ht] <;>omega

end
end Coverage.Direct
