import Coverage.ArcCarry
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def arcA (q : ℕ) (H : ℕ → ℕ) (i : ℕ) : ℤ := 2^arcBit q H i
def arcY (x q : ℕ) (H : ℕ → ℕ) (i : ℕ) : ℤ := arcA q H i * arcOdd x i

structure ArcTrace (p q : ℕ) (r : ℕ → ℕ) (y a : ℕ → ℤ) : Prop where
  bound : ∀ i, r i < q
  next : ∀ i, r (i+1)=arcJump p q (r i)
  step : ∀ i, arcFac p q (r i) * y (i+1)=3*y i+a i
  rp : Function.Periodic r q
  yp : Function.Periodic y q
  ap : Function.Periodic a q
  pos : ∀ i, 0 < y i
  low : ∀ i, a i=1 ∨ a i=2
  high : ∀ i, p ≤ q+r i+16 → a i=1
  base : ∃ i < q, r i=0 ∧ a i=1
  unique : ∀ i < q, ∀ j < q, y i=y j → i=j

theorem arc_lift_of (C : type_of% @arc_carry)
    {x p q : ℕ} {H : ℕ → ℕ} (c : ArcClock x p q) (d : ArcLevelsData x p q 16 H)
    (hl : q < p) (hu : p < 2*q) :
    ArcTrace p q (arcRank q H) (arcY x q H) (arcA q H) := by
  have hq : 0 < q := by omega
  have hb (i : ℕ) : arcBit q H i < 2 :=
    (Nat.div_lt_iff_lt_mul hq).mpr (by have := d.bound i;omega)
  have hr (i : ℕ) : arcRank q H i < q := Nat.mod_lt _ hq
  have hap : Function.Periodic (arcA q H) q := by
    intro i
    simp only [arcA,arcBit,d.period i]
  have hal (i) : arcA q H i=1 ∨ arcA q H i=2 := by
    rcases (show arcBit q H i=0 ∨ arcBit q H i=1 by have := hb i;omega) with h|h <;>
      simp [arcA,h]
  refine ⟨hr,fun i => (C d hl hu i).1,?_,?_,?_,hap,?_,hal,?_,?_,?_⟩
  · intro i
    have he := (C d hl hu i).2
    have hc : (2:ℤ)^arcLen x i*(arcOdd x (i+1):ℤ)=3*arcOdd x i+1 := by
      exact_mod_cast c.update i
    rw [(arc_jump_div hl hu (hr i)).2.2]
    unfold arcY arcA
    rw [←mul_assoc,←pow_add,add_comm (arcDeg p q _),he,pow_add,mul_assoc,hc]
    ring
  · intro i
    simp only [arcRank,d.period i]
  · intro i
    rw [arcY,arcY,hap i,c.period i]
  · intro i
    have := c.pos i
    unfold arcY arcA
    positivity
  · intro i hi
    have hm : arcRank q H i+q*arcBit q H i=H i := Nat.mod_add_div _ _
    have ht := d.bound i
    rcases (show arcBit q H i=0 ∨ arcBit q H i=1 by have := hb i;omega) with h|h
    · simp [arcA,h]
    rw [h,mul_one] at hm
    omega
  · obtain ⟨i,hi,hz⟩ := d.base
    exact ⟨i,hi,by simp [arcRank,hz],by simp [arcA,arcBit,hz]⟩
  intro i hi j hj he
  apply c.unique i hi j hj
  have h1 := c.odd i
  have h2 := c.odd j
  unfold arcY at he
  rcases hal i with h|h <;> rcases hal j with h'|h' <;> rw [h,h'] at he <;> omega

theorem arc_lift {x p q : ℕ} {H : ℕ → ℕ} (c : ArcClock x p q) (d : ArcLevelsData x p q 16 H)
    (hl : q < p) (hu : p < 2*q) :
    ArcTrace p q (arcRank q H) (arcY x q H) (arcA q H) :=
  arc_lift_of arc_carry c d hl hu
end
end Coverage.Direct
