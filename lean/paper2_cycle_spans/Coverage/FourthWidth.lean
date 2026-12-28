import Coverage.ReverseFour
import Coverage.CrossScale
import Coverage.SidLevels
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct

theorem four_order_step {u v a b x : ℕ} (hx : x ≤ v) (hy : u ≤ 4*x)
    (h : 2^b*v < 2^a*u) : 2^b*(3*v+1) < 2^a*(3*u+1) := by
  by_cases he : b ≤ a
  · have ht : (2:ℕ)^b ≤ 2^a := Nat.pow_le_pow_right (by decide) he
    linarith
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (show a < b by omega)
  rw [hk,add_assoc,pow_add,mul_assoc] at h ⊢
  have hn := (Nat.mul_lt_mul_left (by positivity)).mp h
  apply (Nat.mul_lt_mul_left (by positivity)).mpr
  by_cases ho : k=0
  · subst k
    norm_num at hn ⊢
    omega
  have ht : 4 ≤ (2:ℕ)^(k+1) :=
    Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (by omega : 2 ≤ k+1)
  have hh := Nat.mul_le_mul ht hx
  omega

theorem four_order_of (Arg0 : type_of% @cross_scale) {x p q u v a : ℕ} (hx : LeastBad x) (hb : FourthBound x)
    (l : ArcLoop x p q) (h : crossZ x v < 2^a*crossZ x u) (n : ℕ) :
    crossZ x (v+n) < 2^a*crossZ x (u+n) := by
  have d := Arg0 l
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Nat.add_succ,d.step]
    unfold crossZ at ih ⊢
    rw [←mul_assoc,←pow_add] at ih
    have ho := four_order_step (show x ≤ arcOdd x (v+n) from hx.2 _ (hx.1.along _))
      (hb (u+n)) ih
    rw [pow_add] at ho
    linarith only [ho]

theorem four_order {x p q u v a : ℕ} (hx : LeastBad x) (hb : FourthBound x)
    (l : ArcLoop x p q) (h : crossZ x v < 2^a*crossZ x u) (n : ℕ) :
    crossZ x (v+n) < 2^a*crossZ x (u+n) :=
  four_order_of cross_scale hx hb l h n

theorem four_width_of (S : type_of% @four_order) (C : type_of% @cross_scale)
    {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q)
    (hq : 0 < q) : SidSpan x p q 1 := by
  have d := C l
  have step {i j : ℕ} (h : i < j) :
      q*arcTick x i+p*j < q*arcTick x j+p*i+2*q := by
    let A := arcTick x j-arcTick x i+2
    have ht : arcTick x j+2 = A+arcTick x i := by
      have := arc_mono l.bad.1 h
      unfold A
      omega
    obtain ⟨L,hl⟩ := Nat.exists_eq_add_of_le h.le
    have ho : crossZ x j < 2^A*crossZ x i := by
      unfold crossZ
      rw [←mul_assoc,←pow_add,←ht,pow_add,mul_assoc]
      apply (Nat.mul_lt_mul_left (by positivity)).mpr
      have hr : x ≤ arcOdd x i := hx.2 _ (hx.1.along _)
      have hs := hb j
      have hh := (arc_tick_spec hx.1.1 j).2
      norm_num
      omega
    have it (n : ℕ) (hn : 0 < n) : crossZ x (i+n*L) < 2^(n*A)*crossZ x i := by
      induction n with
      | zero => omega
      | succ n ih =>
        rw [Nat.succ_mul,show i+(n*L+L)=j+n*L by omega,Nat.succ_mul,add_comm (n*A),
          pow_add,mul_assoc]
        apply lt_of_lt_of_le (S hx hb l ho (n*L))
        apply Nat.mul_le_mul_left
        rcases n.eq_zero_or_pos with h₀|h₀
        · simp [h₀]
        exact (ih h₀).le
    have hp := it q hq
    rw [mul_comm q L,d.lap] at hp
    have hlp : L*p < q*A := by
      by_contra! he
      exact hp.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))
    rw [hl] at ht ⊢
    linarith only [hlp,congrArg (fun z => q*z) ht]
  intro s hs t ht ho hv
  have hu : arcTick x (odds s x)=s := arc_unique l.bad.1 rfl ho
  have hw : arcTick x (odds t x)=t := arc_unique l.bad.1 rfl hv
  have hi : odds s x < q := (d.clocks.before _).mp (by rw [hu];exact hs)
  have hk := step (show odds s x < odds t x+q by omega)
  rw [hu,d.clocks.jump,hw] at hk
  linarith

theorem four_width {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x)
    (l : ArcLoop x p q) (hq : 0 < q) : SidSpan x p q 1 :=
  four_width_of four_order cross_scale hx hb l hq

end Coverage.CoprimeAttack.Fourth
