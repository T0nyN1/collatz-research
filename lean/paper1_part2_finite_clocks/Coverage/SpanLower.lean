import Coverage.SpanFixed
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable {A : ℕ} {c : ℕ → ℕ}

theorem span_lower_of (F0 : type_of% @span_fixed) (L : type_of% @ahead_lower) :
    ∀ {d p k A : ℕ}, 0<d → 0<p → 8192≤k → 3*p≤k → 192*(spanBase A)^3≤k → ∀ x,
      (2^k)^2 ≤ (2*8^spanBase A)^2*(3*k+1)*(hits (late d x p (spanFixed A k)) k)^2 := by
  intro d p k A hd hp hk hq ha x
  obtain ⟨hr,hm,hl,ht⟩ := F0 ha
  have he := L hd hp hk (span_shift hq) hr hm hl x
  have hv : (2*8^spanBase A)^2*(3*k+1)=4*(64^spanBase A*(3*k+1)) := by
    rw [mul_pow,←pow_mul 8,mul_comm (spanBase A),pow_mul 8]
    ring
  rw [hv]
  exact shorter_bound ht he

theorem span_lower (hd : 0<d) (hp : 0<p) (hk : 8192≤k)
    (hq : 3*p≤k) (ha : 192*(spanBase A)^3≤k) (x : ℕ) :
    (2^k)^2 ≤ (2*8^spanBase A)^2*(3*k+1)*(hits (late d x p (spanFixed A k)) k)^2 :=
  span_lower_of span_fixed ahead_lower hd hp hk hq ha x

end
end Coverage.Shade
