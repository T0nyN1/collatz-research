import Coverage.FourthTightChoice
import Coverage.FourthTightExtract
import Coverage.TrioHeight
import Coverage.TrioBlock
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Coverage.CoprimeAttack.Trio

theorem tight_huge_of (C : type_of% @tight_choice) (H : type_of% @trio_height)
    (P : type_of% @sid_peak) (Q : type_of% @tight_average)
    (T0 : type_of% @trio_pattern) (R : type_of% @tight_extract) (B : type_of% @trio_block)
    {p q : ℕ} {y a : ℕ → ℤ} (b : TightBoard p q y a)
    (hq : 10^540 < q) (hl : 0 < Sep.delta p q) : False := by
  obtain ⟨n,hn,hu,hm⟩ := C hq
  let M := 128*27^n/2^n+1
  let N := 64*53^n/4^n+1
  let t := 661*n/50+8
  let s := 93*n/50
  have hN : 64*53^n < N*4^n := by
    simpa only [N,mul_comm (4^n)] using Nat.lt_mul_div_succ (64*53^n) (show 0<4^n by positivity)
  have hq₀ : 20*M ≤ q := (Nat.mul_le_mul_right M (by omega : 20 ≤ 20*n)).trans hm.le
  have hq' : 10*(M+q/496) ≤ q := by omega
  have ht : 1000 ≤ t := by unfold t;omega
  obtain ⟨X,hx,hmax⟩ := P b.band b.data
  have hp := b.band.low
  have hp' := b.band.high
  have hy : 6*X < (3:ℝ)^t := H (by omega) (by omega) hl hx hu rfl
  obtain ⟨r,d,he⟩ := Q b.band hn hm (show t=661*n/50+8 by rfl)
  obtain ⟨h₁,h₂,h₃⟩ := T0 b.band d ht
  obtain ⟨f,hf⟩ := R b d hq' rfl he hmax hy
  exact B (s:=s) hn rfl rfl hN h₁ h₂ rfl h₃ hf

theorem tight_huge {p q : ℕ} {y a : ℕ → ℤ} (b : TightBoard p q y a)
    (hq : 10^540 < q) (hl : 0 < Sep.delta p q) : False :=
  tight_huge_of tight_choice trio_height sid_peak tight_average trio_pattern
    tight_extract trio_block b hq hl

end Coverage.CoprimeAttack.Fourth
