import Coverage.TrioBlock
import Coverage.TrioChoice
import Coverage.TrioHeight
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.CoprimeAttack.Trio

theorem trio_huge_of (C : type_of% @trio_choice) (H : type_of% @trio_height)
    (P : type_of% @sid_peak) (Q : type_of% @trio_quiet)
    (T0 : type_of% @trio_pattern) (R : type_of% @trio_extract) (B : type_of% @trio_block)
    {p q : ℕ} {y a : ℕ → ℤ} (b : TrioBoard p q y a)
    (hq : 10^540<q) (hl : 0<Sep.delta p q) : False := by
  obtain ⟨n,hn,hu,hm⟩ := C hq
  let M := 64*53^n/4^n+1
  let t := 661*n/50+8
  let s := 93*n/50
  have hM : 64*53^n<M*4^n := by
    simpa only [M,mul_comm (4^n)] using Nat.lt_mul_div_succ (64*53^n) (show 0<4^n by positivity)
  have hq' : 10*M≤q := (Nat.mul_le_mul_right M (by omega : 10≤20*n)).trans hm.le
  have ht : 1000≤t := by unfold t;omega
  have ht' : t*M<q := (Nat.mul_le_mul_right M (by unfold t;omega : t≤20*n)).trans_lt hm
  obtain ⟨X,hx,hmax⟩ := P b.band b.data
  have hp := b.band.low
  have hp' := b.band.high
  have hy : 6*X<(3:ℝ)^t := H (by omega) (by omega) hl hx hu rfl
  obtain ⟨r,d⟩ := Q b.band ht'
  obtain ⟨h₁,h₂,h₃⟩ := T0 b.band d ht
  obtain ⟨f,hf⟩ := R b d hq' hmax hy
  exact B (s:=s) hn rfl rfl hM h₁ h₂ rfl h₃ hf

theorem trio_huge {p q : ℕ} {y a : ℕ → ℤ} (b : TrioBoard p q y a)
    (hq : 10^540<q) (hl : 0<Sep.delta p q) : False :=
  trio_huge_of trio_choice trio_height sid_peak trio_quiet trio_pattern trio_extract trio_block b hq hl
end
end Coverage.Direct
