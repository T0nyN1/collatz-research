import Coverage.ExtFourOrder
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem ext_four_width_of (S : type_of% @ext_four_order) (C : type_of% @cross_scale)
    {w x p q : ℕ} (hx : ∀ i,w≤arcOdd x i) (hb : ∀ i,arcOdd x i≤4*w) (l : ArcLoop x p q)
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
      have hr : w ≤ arcOdd x i := hx _
      have hs := hb j
      have hh := (arc_tick_spec l.bad.1 j).2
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

theorem ext_four_width {w x p q : ℕ} (hx : ∀ i,w≤arcOdd x i) (hb : ∀ i,arcOdd x i≤4*w)
    (l : ArcLoop x p q) (hq : 0 < q) : SidSpan x p q 1 :=
  ext_four_width_of ext_four_order cross_scale hx hb l hq

end
end Coverage.Direct
