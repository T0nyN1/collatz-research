import Coverage.ArcTime
import Coverage.ArcFloor
import Coverage.Ratio
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Real Pay Finset

structure ArcLoop (x p q : ℕ) : Prop where
  bad : Bad x
  pos : 0 < p
  back : F p x = x
  count : odds p x = q
  simple : Simple p x

theorem arc_cost (K : type_of% @low_check) {x : ℕ} (hx : Bad x) (t : ℕ) :
    196608*Pay.harmonic t x ≤ odds t x := by
  unfold Pay.harmonic
  induction t with
  | zero => simp [odds]
  | succ t ih =>
    have h := low_floor K (hx.along t)
    have h1 : (196608:ℝ) ≤ orbit T t x := by
      exact_mod_cast (show 196608 ≤ orbit T t x from h)
    have hu : 196608 * rate (orbit T t x) ≤ ((orbit T t x%2:ℕ):ℝ) := by
      rcases Nat.mod_two_eq_zero_or_one (orbit T t x) with he|he
      · simp [rate,he]
      simp only [rate,he,one_ne_zero,ite_false,Nat.cast_one]
      rw [←mul_div_assoc,div_le_iff₀ (by linarith only [h1])]
      linarith only [h1]
    rw [sum_range_succ,odds,Nat.cast_add]
    linarith only [ih,hu]

theorem arc_positive {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (he : F p x=x) :
    0 < Sep.delta p (odds p x) := by
  obtain ⟨t,ht⟩ := some_odd x hx
  have hf : F p (F t x)=F t x := by rw [←addF,add_comm,addF,he]
  have hg : odds (t+p) x=odds (p+t) x := by rw [add_comm]
  rw [odds_add,odds_add x p,he] at hg
  have hh := cycle_ratio hp ht hf
  rw [show odds p (F t x)=odds p x by omega] at hh
  have hu := Real.log_lt_log (by positivity) (show (3:ℝ)^odds p x < 2^p by exact_mod_cast hh)
  rw [log_pow,log_pow] at hu
  exact sub_pos.mpr hu

theorem arc_turn_of (K : type_of% @low_check) (D : type_of% @arc_floor)
    {x p q : ℕ} (hx : Bad x) (hp : 0 < p) (he : F p x=x) (hc : odds p x=q) :
    306 ≤ q ∧ 1584*q < 1000*p ∧ 1000*p < 1586*q ∧
    0 < Sep.delta p q ∧ 589824*Sep.delta p q ≤ q := by
  have hq : 0 < q := by
    by_contra! hm
    have hd := arc_drop (show odds p x=0 by omega)
    rw [he] at hd
    exact (show x < 2^p*x from by
      simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ (show 1 < (2:ℕ) by decide) hp.ne') hx.1).ne hd.symm
  have hl := arc_positive hx.1 hp he
  have hh := path_log hx.1 p
  change orbit T p x=x at he
  rw [he] at hh
  have hs := arc_cost K hx p
  rw [hc] at hl hh hs
  have hu : 589824*Sep.delta p q ≤ q := by
    unfold Sep.delta
    linarith only [hh,hs]
  obtain ⟨h₁,h₂,h₃⟩ := D hq hl hu
  exact ⟨h₁,h₂,h₃,hl,hu⟩

theorem arc_turn {x p q : ℕ} (hx : Bad x) (hp : 0 < p) (he : F p x=x) (hc : odds p x=q) :
    306 ≤ q ∧ 1584*q < 1000*p ∧ 1000*p < 1586*q ∧
    0 < Sep.delta p q ∧ 589824*Sep.delta p q ≤ q :=
  arc_turn_of low_check arc_floor hx hp he hc
end
end Coverage.Direct
