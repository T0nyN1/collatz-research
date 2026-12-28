import Coverage.ThirdOrder
import Coverage.ArcLevels
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem third_height_of (S : type_of% @third_order) (C : type_of% @cross_scale)
    {x p q : ℕ} (hx : LeastBad x) (hb : ThirdBound x) (l : ArcLoop x p q)
    (hq : 0<q) : ¬ ArcWidePair x p q 0 := by
  have d := C l
  have step {i j : ℕ} (h : i<j) :
      q*arcTick x i+p*j<q*arcTick x j+p*i+p := by
    let A := arcTick x j-arcTick x i
    have ht : arcTick x j=A+arcTick x i := (Nat.sub_add_cancel (arc_mono hx.1.1 h).le).symm
    obtain ⟨L,hl⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
    have ho : crossZ x j<2^A*crossZ x (i+1) := by
      rw [d.step]
      unfold crossZ
      rw [ht,pow_add,mul_assoc]
      apply (Nat.mul_lt_mul_left (by positivity)).mpr
      have hr : x≤arcOdd x i := hx.2 _ (hx.1.along _)
      have hu : arcOdd x j<3*arcOdd x i+1 := by have := hb j;omega
      linarith only [Nat.mul_lt_mul_of_pos_left hu (show (0:ℕ)<2^arcTick x i by positivity)]
    have it (n : ℕ) (hn : 0<n) :
        crossZ x (i+1+n*L)<2^(n*A)*crossZ x (i+1) := by
      induction n with
      | zero => omega
      | succ n ih =>
        rw [Nat.succ_mul,show i+1+(n*L+L)=j+n*L by omega,Nat.succ_mul,add_comm (n*A),
          pow_add,mul_assoc]
        apply lt_of_lt_of_le (S hx hb l ho (n*L))
        apply Nat.mul_le_mul_left
        rcases n.eq_zero_or_pos with h₀|h₀
        · simp [h₀]
        exact (ih h₀).le
    have hp := it q hq
    rw [mul_comm q L,d.lap] at hp
    have hlp : L*p<q*A := by
      by_contra! he
      exact hp.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))
    rw [hl] at ht ⊢
    rw [ht]
    linarith only [hlp]
  rintro ⟨s,hs,t,ht,ho,hv,he⟩
  have hu : arcTick x (odds s x)=s := arc_unique hx.1.1 rfl ho
  have hw : arcTick x (odds t x)=t := arc_unique hx.1.1 rfl hv
  have hi : odds s x<q := (d.clocks.before _).mp (by rw [hu];exact hs)
  have hk := step (show odds s x<odds t x+q by omega)
  rw [hu,d.clocks.jump,hw] at hk
  linarith

theorem third_height {x p q : ℕ} (hx : LeastBad x) (hb : ThirdBound x) (l : ArcLoop x p q)
    (hq : 0<q) : ¬ ArcWidePair x p q 0 :=
  third_height_of third_order cross_scale hx hb l hq
end
end Coverage.Direct
