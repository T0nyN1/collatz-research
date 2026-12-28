import Coverage.Limit
namespace Coverage.Pay
open Collatz

def M := 196608

def drops (x : ℕ) : ℕ → ℕ → Bool
  | 0,y => decide (y < x)
  | r+1,y => decide (y < x) || drops x r (T y)

/-- A binary split ensures logarithmic recursion depth in the number of starts. -/
def part : ℕ → ℕ → Bool
  | 0,i => drops (4*i+3) 135 (4*i+3)
  | s+1,i => part s i && part s (i+2^s)

set_option maxHeartbeats 30000000
set_option maxRecDepth 3000

theorem first : part 14 0 = true := by decide +kernel
theorem second : part 14 16384 = true := by decide +kernel
theorem third : part 14 32768 = true := by decide +kernel
end Coverage.Pay
