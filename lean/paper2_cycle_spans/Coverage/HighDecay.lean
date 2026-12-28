import Coverage.Vault
import Coverage.Trim
namespace Coverage.Pay
open Collatz Finset

theorem full_decay (A : type_of% @sqrt_life) (T0 : type_of% @transfer) {n t x : ℕ}
    (hn : 16 ≤ n) (hh : HighAt n t x) (hs : Simple t x) :
    harmonic t x ≤ 128*rho^n := by
  let y := fun i => orbit T i x
  let S := (range t).image y
  let l := S.sup id + 1
  have h1 (i) (hi : i ∈ range t) :
      charge t x i ≤ chest n l (y i) + edge n (t-i-1) + lonely n (y i) := by
    have ht := mem_range.mp hi
    apply pay_high T0 hn
    · intro j hj
      rw [← orbit_join]
      exact hh _ (by omega)
    · omega
    · have h : y i ≤ S.sup id := le_sup (f:=id) (mem_image_of_mem _ hi)
      exact Nat.lt_succ_of_le h
  have hb := chest_bound A n l S
  unfold S at hb
  rw [sum_image hs] at hb
  have h2 := (telescope t x).trans (sum_le_sum h1)
  rw [sum_add_distrib,sum_add_distrib] at h2
  have he : ∑ i ∈ range t, lonely n (y i) ≤ coin n := lonely_bound n t x
  linarith only [hb,h2,edge_bound n t,he,edge_small hn,pow_nonneg rho_pos.le n]

theorem trim_harm {t x : ℕ} (hs : OddSimple t x) :
    ∃ s ≤ t, Simple s x ∧ harmonic s x = harmonic t x := by
  induction t with
  | zero => exact ⟨0,le_rfl,by simp [Simple,Set.InjOn],rfl⟩
  | succ t ih =>
    by_cases h : orbit T t x % 2=1
    · exact ⟨t+1,le_rfl,odd_end hs h,rfl⟩
    obtain ⟨s,h1,h2,h3⟩ := ih (fun i j hi hj => hs i j hi (by omega))
    have he : orbit T t x % 2=0 := by omega
    refine ⟨s,by omega,h2,?_⟩
    rw [h3,harmonic,harmonic,sum_range_succ,rate,ite_eq_left he,add_zero]

theorem high_decay_of (A : type_of% @sqrt_life) (T0 : type_of% @transfer) :
    ∀ {n t x : ℕ}, 16 ≤ n → HighAt n t x → OddSimple t x →
      harmonic t x ≤ 128*rho^n := by
  intro n t x hn hh hs
  obtain ⟨s,hl,ha,hb⟩ := trim_harm hs
  rw [←hb]
  exact full_decay A T0 hn (fun i hi => hh _ (hi.trans_le hl)) ha

/-- Uniform in the absolute length of the path. The endpoint is unrestricted. -/
theorem high_decay {n t x : ℕ} (hn : 16 ≤ n) (hh : HighAt n t x) (hs : OddSimple t x) :
    harmonic t x ≤ 128*rho^n :=
  high_decay_of sqrt_life transfer hn hh hs

end Coverage.Pay
