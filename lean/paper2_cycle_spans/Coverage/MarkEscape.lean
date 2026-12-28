import Coverage.MarkScale
import Coverage.RayRoot
import Coverage.MarkJoin
-- T289 (audit copy): import block pruned; removed: 
namespace Coverage.Mark
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Ray Pay
noncomputable section

theorem choose_ceiling {x : ℕ} {v : ℝ} (hx : 0<x) (hv : 0<v) :
    ∃ n : ℕ, 16≤n ∧ 141*rho^n<v/x := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0<v/x/141 by positivity) rho_lt
  refine ⟨m+16,by omega,?_⟩
  have h : rho^(m+16) ≤ rho^m := pow_le_pow_of_le_one rho_pos.le rho_lt.le (by omega)
  linarith only [h,hm]

theorem pass_low (H : type_of% @high_decay) (C : type_of% @low_check)
    {x a t s n : ℕ} {v w : ℝ} (hx : Fresh x) (h : Tag x v) (g : Tag a w)
    (he : Meet x v t a w s) (hn : 16≤n) (hc : 141*rho^n<v/x) :
    ∃ j≤s, F j a < 3*2^n := by
  by_contra! hu
  have hp : 0<x := by have := h.1;omega
  have hr := (rel_of_meet he.1.symm).fresh hx
  have h1 := H hn (show HighAt n s a from fun j hj => hu j hj.le)
    (oddSimple_of_simple hr.injOn)
  have h2 := common_scale C (fresh_bad hp hx) h g he
  have ha : 2^n≤a := by
    have hh : 3*2^n≤a := hu 0 (Nat.zero_le _)
    omega
  have h3 : 13/(a:ℝ) ≤ 13*rho^n := by
    have he' : (2:ℝ)^n≤a := by exact_mod_cast ha
    calc
      _ ≤ 13/(2:ℝ)^n := div_le_div_of_nonneg_left (by norm_num) (by positivity) he'
      _ = 13*(1/2:ℝ)^n := by rw [div_pow,one_pow];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (show (1:ℝ)/2≤rho by norm_num [rho]) n) (by norm_num)
  linarith only [h1,h2,h3,hc]

def Limits (x y : ℕ) (b : ℤ) :=
  ∀ t s, F t x=F s y → (odds t x:ℤ)-odds s y≤b ∧ (t:ℤ)-s≤b

theorem limit_one {x : ℕ} (hx : Fresh x) (y : ℕ) : ∃ b : ℤ, Limits x y b := by
  by_cases h : ∃ t s, F t x=F s y
  · obtain ⟨l,u,hl⟩ := h
    refine ⟨(odds l x:ℤ)+l,?_⟩
    intro t s ht
    have he : t+u=l+s := hx (show F (t+u) x=F (l+s) x by
      rw [addF,addF l,ht,hl,←addF,←addF,Nat.add_comm u s])
    have h1 : odds (t+u) x=odds (l+s) x := by rw [he]
    have h2 : odds (s+u) y=odds (u+s) y := by rw [Nat.add_comm s u]
    change orbit T t x=orbit T s y at ht
    change orbit T l x=orbit T u y at hl
    rw [odds_join,odds_join l,ht,hl] at h1
    rw [odds_join,odds_join u] at h2
    omega
  exact ⟨0,fun t s he => (h ⟨t,s,he⟩).elim⟩

theorem limit_set {x : ℕ} (hx : Fresh x) (N : ℕ) :
    ∃ b : ℤ, ∀ y<N, Limits x y b := by
  induction N with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := limit_one hx N
    refine ⟨max b d,fun y hy t s he => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hy) with rfl|hl
    · have := hd t s he;omega
    have := hb y hl t s he;omega

theorem mark_escape_of (H : type_of% @high_decay) (C : type_of% @low_check) :
    ∀ {x : ℕ} {v : ℝ}, Fresh x → Tag x v → Bounded x v := by
  intro x v hx h
  have hp : 0<x := by have := h.1;omega
  obtain ⟨n,hn,hc⟩ := choose_ceiling hp (gate h).1
  obtain ⟨b,hb⟩ := limit_set hx (3*2^n)
  refine ⟨b,?_⟩
  rintro a w k d g ⟨t,s,he,hk,hd⟩
  obtain ⟨j,hj,hl⟩ := pass_low H C hx h g he hn hc
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hj
  have ht := hb _ hl t p (by rw [←addF,he.1])
  rw [odds_join] at hk
  unfold F at ht
  omega

theorem mark_escape {x : ℕ} {v : ℝ} (hx : Fresh x) (h : Tag x v) : Bounded x v :=
  mark_escape_of high_decay low_check hx h

end
end Coverage.Mark
