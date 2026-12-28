import Coverage.SpanLog
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable {A : ℕ} {c : ℕ → ℕ}

theorem span_count_of (S : type_of% @span_log) (L : type_of% @ahead_lower) :
    ∀ {d p k : ℕ}, 0<d → 0<p → 2^24≤k → 3^k*p≤4^k → ∀ x,
    2^k ≤ 4*k*hits (late d x p (spanLog k)) k := by
  intro d p k hd hp hk hq x
  obtain ⟨m,r,hr,hm,hl,hb,ht⟩ := S hk
  have h1 := shorter_bound ht (L hd hp (by omega : 8192≤k) hq hr hm hl x)
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  apply h1.trans
  rw [mul_pow (4*k)]
  apply Nat.mul_le_mul_right
  have hx := Nat.mul_le_mul hb (by omega : 3*k+1≤4*k)
  linarith only [hx]

theorem span_count (hd : 0<d) (hp : 0<p) (hk : 2^24≤k) (hq : 3^k*p≤4^k) (x : ℕ) :
    2^k ≤ 4*k*hits (late d x p (spanLog k)) k :=
  span_count_of span_log ahead_lower hd hp hk hq x

end
end Coverage.Shade
