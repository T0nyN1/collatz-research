import Coverage.MeterHalt
import Coverage.SevenRun
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def torchG (b : ℕ) : ℕ := if b%2=0 then b/2 else (3*b-1)/2

def torchRun : ℕ → ℕ → ℕ
  | 0,b => b
  | j+1,b => torchRun j (torchG b)

def torchWt : ℕ → ℕ → ℕ
  | 0,_ => 0
  | j+1,b => b%2+torchWt j (torchG b)

theorem torch_walk {x b j u : ℕ} (h : x+b=2^j*u) :
    F j x+torchRun j b=3^torchWt j b*u := by
  induction j generalizing x b u with
  | zero => simpa [torchRun,torchWt] using h
  | succ j ih =>
    have he : T x+torchG b=2^j*(3^(b%2)*u) := by
      rw [pow_succ',mul_assoc] at h
      rcases Nat.mod_two_eq_zero_or_one b with hb|hb
      · simp only [torchG,T,hb,↓reduceIte,pow_zero,one_mul]
        split <;> omega
      rw [hb,pow_one,mul_left_comm]
      unfold T torchG;split_ifs <;> omega
    rw [show j+1=1+j by omega,addF 1 j]
    change F j (T x)+torchRun (1+j) b=3^torchWt (1+j) b*u
    rw [Nat.add_comm 1 j,torchRun,torchWt,ih he,pow_add]
    ring

end
end Coverage.Direct
