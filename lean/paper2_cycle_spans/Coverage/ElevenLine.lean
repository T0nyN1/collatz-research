import Coverage.ElevenCap
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

def elevenTen : ℕ → ℕ
  | 0 => 109049
  | 1 => 114881
  | 2 => 122657
  | 3 => 133025
  | 4 => 123629
  | 5 => 131405
  | 6 => 141773
  | 7 => 143069
  | 8 => 153437
  | 9 => 168989
  | 10 => 136751
  | 11 => 144527
  | 12 => 154895
  | 13 => 156191
  | 14 => 166559
  | 15 => 182111
  | 16 => 173687
  | 17 => 184055
  | 18 => 199607
  | 19 => 222935
  | _ => 0

def elevenAff (a b c d e : ℕ) : ℕ :=
  243+81*2^a+27*2^(a+b)+9*2^(a+b+c)+3*2^(a+b+c+d)+2^(a+b+c+d+e)

theorem eleven_table : ∀ a b c d e f : Fin 2,
    a.val+b.val+c.val+d.val+e.val+f.val=3 →
    ∃ i : Fin 20, 81*elevenAff (a.val+1) (b.val+1) (c.val+1) (d.val+1) (e.val+1) +
      85*512=elevenTen i.val := by decide +kernel

theorem eleven_aff {y s : ℕ → ℕ} (hb : ∀ k<6, 2^(s k)*y (k+1)=3*y k+1)
    (hs : s 0+s 1+s 2+s 3+s 4+s 5=9) :
    512*y 6=729*y 0+elevenAff (s 0) (s 1) (s 2) (s 3) (s 4) := by
  change 2^9*y 6=_
  rw [←hs]
  unfold elevenAff
  have aux (k m : ℕ) (hk : k<6) :
      2^(m+s k)*y (k+1)=3*(2^m*y k)+2^m := by
    rw [pow_add,mul_assoc,hb k hk]
    ring
  rw [aux 5 _ (by decide),aux 4 _ (by decide),aux 3 _ (by decide),
      aux 2 _ (by decide),aux 1 _ (by decide),hb 0 (by decide)]
  ring

theorem eleven_line {y s : ℕ → ℕ} {v : ℕ}
    (hb : ∀ k<6, 1≤s k ∧ s k≤2 ∧ 2^(s k)*y (k+1)=3*y k+1)
    (hs : s 0+s 1+s 2+s 3+s 4+s 5=9) (hv : 128*v=81*y 6+85) :
    ∃ i : Fin 20, 65536*v=59049*y 0+elevenTen i.val := by
  have ht := eleven_aff (fun k hk => (hb k hk).2.2) hs
  let t (i : ℕ) : Fin 2 := ⟨(s i-1)%2,by omega⟩


  have hs' (i : ℕ) (hi : i<6) : (t i).val+1=s i := by
    have := hb i hi
    simp only [t]
    omega
  have h₀ := hs' 0 (by decide)
  have h₁ := hs' 1 (by decide)
  have h₂ := hs' 2 (by decide)
  have h₃ := hs' 3 (by decide)
  have h₄ := hs' 4 (by decide)
  have h₅ := hs' 5 (by decide)
  obtain ⟨i,hi⟩ := eleven_table (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (by omega)
  rw [h₀,h₁,h₂,h₃,h₄] at hi
  exact ⟨i,by omega⟩

end
end Coverage.Direct
