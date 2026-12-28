import Coverage.SpanLower
import Coverage.ClockRootScale
-- T307 (public copy): imports added (no longer provided through a pruned import chain)
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable {A : ℕ} {c : ℕ → ℕ}

theorem span_sparse_of (L : type_of% @span_lower) :
    ∀ {d x p : ℕ} {c : ℕ → ℕ}, 0<d → 0<p → Passes d x p c → ∀ A,
      Summable (shortCharge c (spanFixed A)) := by
  intro d x p c hd hp hc A
  apply sparse_table (m:=2*8^spanBase A) (n:=8192+3*p+192*(spanBase A)^3) hc
  intro k hk
  exact L hd hp (by omega) (by omega) (by omega) x

theorem span_sparse (hd : 0<d) (hp : 0<p) (hc : Passes d x p c) (A : ℕ) :
    Summable (shortCharge c (spanFixed A)) :=
  span_sparse_of span_lower hd hp hc A

end
end Coverage.Shade
