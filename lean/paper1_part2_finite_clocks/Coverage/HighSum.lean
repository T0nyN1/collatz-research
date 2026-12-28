import Coverage.ShellBill
namespace Coverage.Pay
open Collatz Finset

theorem high_sum_of (P : type_of% @price16) (T0 : type_of% @transfer) :
    ∀ {t x : ℕ}, High t x → Simple t x → harmonic t x < 193/100 := by
  intro t x hh hs
  let y := fun i => orbit T i x
  let S := (range t).image y
  let l := S.sup id + 1
  have h1 (i) (hi : i ∈ range t) :
      charge t x i ≤ box l (y i) + fringe (t-i-1) + extra (y i) := by
    have ht := mem_range.mp hi
    apply pay_at T0
    · intro j hj
      rw [← orbit_join]
      exact hh _ (by omega)
    · omega
    · have h : y i ≤ S.sup id := le_sup (f:=id) (mem_image_of_mem _ hi)
      exact Nat.lt_succ_of_le h
  have hb := box_bound P l S
  unfold S at hb
  rw [sum_image hs] at hb
  have h2 := (telescope t x).trans (sum_le_sum h1)
  rw [sum_add_distrib,sum_add_distrib] at h2
  have he : ∑ i ∈ range t, extra (y i) ≤ 7/M := extra_bound t x
  have hf := fringe_bound t
  unfold M at he hf
  linarith only [hb,h2,hf,he]

theorem high_sum {t x : ℕ} (hh : High t x) (hs : Simple t x) :
    harmonic t x < 193/100 :=
  high_sum_of price16 transfer hh hs
end Coverage.Pay
