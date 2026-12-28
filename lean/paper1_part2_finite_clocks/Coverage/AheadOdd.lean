import Coverage.AheadStart
import Coverage.AheadAbsorb
import Coverage.GapTail
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem ahead_count (d x p k t : ℕ) :
    hits (skewed d x p t) k ≤ hits (late d x p t) k+hits (spilled d x p t) k := by
  unfold hits
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro n hn
  obtain ⟨h,hs⟩ := mem_filter.mp hn
  by_cases he : late d x p t n
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,he⟩))
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,hs,he⟩))

theorem range_extend (hr : 0<r) (hl : 192*m*r^2≤k) : m≤m*r ∧ 28*(m*r)≤k := by
  refine ⟨Nat.le_mul_of_pos_right m hr,?_⟩
  have h1 := Nat.mul_le_mul_left (192*m) (Nat.le_self_pow (by decide : (2:ℕ)≠0) r)
  linarith only [hl,h1,Nat.zero_le (m*r)]

theorem ahead_odd_of (G : type_of% @gap_tail) (S : type_of% @ahead_start)
    (A : type_of% @ahead_absorb) :
    ∀ {d p k m r : ℕ}, Odd d → 0<p → 8192≤k → 3^k*p≤4^k → 0<r → m≤r →
    192*m*r^2≤k → ∀ x,
    (2^k)^2 ≤ 4*(64^m*(3*k+1))*(hits (late d x p (k+m*r)) k)^2 := by
  intro d p k m r hd hp hk hq hr hm hl x
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have hs := S (by omega) hp hq (show 2^e∣p from ⟨u,he⟩) hl
  have hg := G hd (hd.mul hu) (show d*p=2^e*(d*u) by rw [he];ring) hr hm hs x
  obtain ⟨h1,h2⟩ := range_extend hr hl
  have ha := A hd hk h1 h2 hq x
  rw [show (4:ℕ)^k=(2^k)^2 by rw [←pow_mul,mul_comm,pow_mul];rfl] at ha
  exact subtract_sq (hg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (ahead_count d x p k (k+m*r)) _))) ha

theorem ahead_odd (hd : Odd d) (hp : 0<p) (hk : 8192≤k) (hq : 3^k*p≤4^k)
    (hr : 0<r) (hm : m≤r) (hl : 192*m*r^2≤k) (x : ℕ) :
    (2^k)^2 ≤ 4*(64^m*(3*k+1))*(hits (late d x p (k+m*r)) k)^2 :=
  ahead_odd_of gap_tail ahead_start ahead_absorb hd hp hk hq hr hm hl x

end
end Coverage.Shade
