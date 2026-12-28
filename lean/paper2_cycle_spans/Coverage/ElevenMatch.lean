import Coverage.ElevenOrder
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

def elevenWt (w : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => elevenWt w i h + elevenQ (w (i+h))

theorem eleven_wt_small (w : ℕ → ℕ) (i h : ℕ) :
    12*h≤elevenWt w i h ∧ elevenWt w i h≤17*h := by
  induction h with
  | zero => simp [elevenWt]
  | succ h ih =>
    rw [elevenWt,elevenQ]
    split <;>omega

theorem eleven_wt {K h i : ℕ} {w : ℕ → ℕ}
    (H : ElevenSpacing K w) (hK : i+h≤K) :
    1+13*h≤4+elevenWt w i h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases ha : h<4
    · have := (eleven_wt_small w i h).1;omega
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 4≤h by omega)
    have hl := ih n (by omega) (by omega)
    have hf := H.four (i+n) (by omega)
    rw [show h=n+4 by omega,elevenWt,elevenWt,elevenWt,elevenWt]
    rw [←Nat.add_assoc i n 3,←Nat.add_assoc i n 2,←Nat.add_assoc i n 1]
    unfold elevenQ
    split_ifs <;>omega

theorem eleven_mod {x i j h K : ℕ} {y w : ℕ → ℕ} (H : ElevenTrack x K y w)
    (he : ∀ k<h, w (i+k)=w (j+k)) (ha : i+h≤K) (hb : j+h≤K) :
    y (i+h) ≡ y (j+h) [MOD 3^(4+elevenWt w i h)] := by
  induction h with
  | zero =>
    obtain ⟨u,hu⟩ := (H.head i (by omega)).base
    obtain ⟨v,hv⟩ := (H.head j (by omega)).base
    change y i%81=y j%81
    omega
  | succ h ih =>
    have prev := ih (fun k hk => he k (by omega)) (by omega) (by omega)
    have h₁ := (H.move (i+h) (by omega)).line
    have h₂ := (H.move (j+h) (by omega)).line
    rw [←he h (by omega)] at h₂
    have ht := (prev.mul_left' (3^elevenQ (w (i+h)))).add_right (elevenC (w (i+h)))
    rw [←h₁,←h₂,←pow_add] at ht
    rw [←Nat.add_assoc,←Nat.add_assoc j,elevenWt,←Nat.add_assoc]
    apply Nat.ModEq.cancel_left_of_coprime
      ((show Nat.Coprime 3 2 by decide).pow _ (elevenP (w (i+h))))
    exact Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 (by omega)) ht

theorem eleven_match_of (D : type_of% @eleven_order) (E : type_of% @eleven_encode)
    {x i j h K : ℕ} {y w : ℕ → ℕ} (H : ElevenTrack x K y w)
    (hu : x≤3^(2+13*h)) (ha : i+h≤K) (hb : j+h≤K)
    (hi : ElevenWord (fun k => w (i+k)) h) (hj : ElevenWord (fun k => w (j+k)) h)
    (he : elevenKey (fun k => w (i+k)) h=elevenKey (fun k => w (j+k)) h) :
    y (i+h)=y (j+h) := by
  have ht := eleven_mod H (E hi hj he).2 ha hb
  have hpow := Nat.pow_le_pow_right (by decide : (0:ℕ)<3) (eleven_wt (D H) ha)
  rw [show 2+13*h=1+13*h+1 by omega,pow_succ] at hu
  have h₁ := (H.head _ ha).low
  have h₂ := (H.head _ ha).high
  have h₃ := (H.head _ hb).low
  have h₄ := (H.head _ hb).high
  apply ht.eq_of_abs_lt
  rw [abs_lt]
  omega

theorem eleven_match {x i j h K : ℕ} {y w : ℕ → ℕ} (H : ElevenTrack x K y w)
    (hu : x≤3^(2+13*h)) (ha : i+h≤K) (hb : j+h≤K)
    (hi : ElevenWord (fun k => w (i+k)) h) (hj : ElevenWord (fun k => w (j+k)) h)
    (he : elevenKey (fun k => w (i+k)) h=elevenKey (fun k => w (j+k)) h) :
    y (i+h)=y (j+h) :=
  eleven_match_of eleven_order eleven_encode H hu ha hb hi hj he

end
end Coverage.Direct
