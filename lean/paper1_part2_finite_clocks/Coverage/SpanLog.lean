import Coverage.SpanScale
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable {A : ℕ} {c : ℕ → ℕ}

def spanLog (k : ℕ) := k+(k*k.log2).sqrt/40

theorem span_round (hj : 4*j≤29*m) (hr : 24≤r) (hk : k<192*m*(r+1)^2) :
    (k*j).sqrt/40 ≤ m*r := by
  have h0 := Nat.pow_le_pow_left (by omega : 16*(r+1)≤17*r) 2
  have h1 : k*j≤(40*(m*r))^2 := by
    have h2 := Nat.mul_le_mul_right (192*m*(r+1)^2) hj
    have h3 := Nat.mul_le_mul_left (m^2) h0
    linarith only [Nat.mul_le_mul_right j hk.le,h2,h3,Nat.zero_le (m^2*r^2)]
  have ht : (k*j).sqrt≤40*(m*r) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    apply le_trans _ h1
    rw [pow_two]
    exact Nat.sqrt_le _
  omega

theorem span_log_of (R : type_of% @span_root) (S : type_of% @span_scale) :
    ∀ {k : ℕ}, 2^24≤k → ∃ m r, 0<r ∧ m≤r ∧ 192*m*r^2≤k ∧
      64^m≤k ∧ spanLog k ≤ k+m*r := by
  intro k hk
  have hn : k≠0 := by omega
  have hj := (Nat.le_log2 hn).mpr hk
  obtain ⟨h1,h2,h3⟩ := S hj
  have he := Nat.log2_self_le hn
  obtain ⟨hc,hl,hu⟩ := R (by omega : 0<k.log2/6) k
  have hr := hu k.log2 (calc
      _ ≤ 192*k.log2*k.log2^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 192*k.log2^3 := by ring
      _ ≤ k := h1.trans he)
  exact ⟨_,_,by omega,by omega,hc,h3.trans he,Nat.add_le_add_left
    (span_round h2 (hj.trans hr) hl) _⟩

theorem span_log (hk : 2^24≤k) :
    ∃ m r, 0<r ∧ m≤r ∧ 192*m*r^2≤k ∧ 64^m≤k ∧ spanLog k ≤ k+m*r :=
  span_log_of span_root span_scale hk

end
end Coverage.Shade
