import Coverage.ElevenShort
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

theorem eleven_stop_of (R : type_of% @ring_rate_delta) (A : type_of% @affine_bound)
    (B : type_of% @arc_separation) (U : type_of% @eleven_cap) (D : type_of% @eleven_short)
    {x n p q h : ℕ} (hx : 196608≤x) (hn : 0<n) (hp : 0<p)
    (hb : ∀ t<p, F t n%2=1 → x≤F t n) (hpos : 0<q) (he : F p n=n) (hc : odds p n=q)
    (hm : ∀ k<h, 3^(2+13*k)<x) (hu : q≤85*elevenCap h) : False := by
  obtain ⟨hq,hl,hv,hg⟩ := R hx hn hp hb hpos he hc
  by_cases h₂ : h≤2
  · have hh : h=2 ∧ q≤765 := by
      interval_cases h <;> simp only [elevenCap] at hu <;> omega
    have hr := ring_rate_short (show FarSlope 8191 32000 from A 8191) hpos (by omega) hl hv
    have := hm 1 (by omega)
    omega
  by_cases h₆ : h≤6
  · have hh : q≤32593590 ∧ (h=3 → q≤50490) := by
      have h₀ : 3≤h := by omega
      interval_cases h <;> simp only [elevenCap] at hu <;>omega
    have hr := ring_rate_short B.1 hpos (by omega) hl hv
    by_cases h₃ : h=3
    · have := hm 2 (by omega)
      omega
    have := hm 3 (by omega)
    omega
  have ht := hu.trans (Nat.mul_le_mul_left 85 (U h).2.2)
  by_cases h₇ : h≤68
  · exact D (by omega) h₇ hpos ht hm hl hv
  have hr := (Nat.pow_le_pow_left ht 6).trans (eleven_rate_six h (by omega))
  have := hm (h-1) (by omega)
  omega

theorem eleven_stop {x n p q h : ℕ} (hx : 196608≤x) (hn : 0<n) (hp : 0<p)
    (hb : ∀ t<p, F t n%2=1 → x≤F t n) (hpos : 0<q) (he : F p n=n) (hc : odds p n=q)
    (hm : ∀ k<h, 3^(2+13*k)<x) (hu : q≤85*elevenCap h) : False :=
  eleven_stop_of ring_rate_delta affine_bound arc_separation eleven_cap eleven_short
    hx hn hp hb hpos he hc hm hu

end
end Coverage.Direct
