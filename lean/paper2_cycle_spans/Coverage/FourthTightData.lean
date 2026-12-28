import Coverage.FourthTightSlope
import Coverage.TrioCell
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct

structure TightBoard (p q : ℕ) (y a : ℕ → ℤ) : Prop where
  band : ArcBand p q
  data : SidData p q (q/10+1) y a
  down : ∀ s < q, q+s < p → a (arcJump p q s) ≤ a s
  stop : ∀ s < q, p+q/496 < q+s → a s = 1

theorem tight_data_of (D : type_of% @four_data) (H : type_of% @tight_slope)
    {x p q : ℕ} (hx : LeastBad x) (ht : Tight x) (l : ArcLoop x p q) :
    ∃ y a, TightBoard p q y a := by
  obtain ⟨y,a,b,h⟩ := D hx (tight_four ht) l
  have c := arc_ticks l
  have := b.band.size
  have := b.band.low
  have := b.band.high
  have h0 : 256*y 0 ≤ 769*(x:ℤ) := by
    obtain ⟨i,he⟩ := track_back c b h (by omega : 0 < q)
    rw [he,b.data.base,one_mul]
    exact_mod_cast ht i
  have ho (r : ℕ) (hr : r < q) (he : p+q/496 < q+r) : a r = 1 := by
    by_contra! hn
    have ha : a r=2 := by have := b.data.low r hr;omega
    have hh := b.data.rule r hr
    rw [arcFac,arcJump,ite_eq_left (by omega),ite_eq_left (by omega),ha] at hh
    obtain ⟨i,hi⟩ := track_back c b h hr
    rw [ha] at hi
    have hm : x ≤ arcOdd x i := hx.2 _ (hx.1.along _)
    have hg := H b h0 (show q+r-p < q by omega) (by omega)
    omega
  exact ⟨y,a,b.band,⟨b.data.rule,b.data.pos,b.data.low,fun r hr hh => ho r hr (by omega),
    b.data.parity,b.data.base⟩,b.down,ho⟩

theorem tight_data {x p q : ℕ} (hx : LeastBad x) (ht : Tight x) (l : ArcLoop x p q) :
    ∃ y a, TightBoard p q y a :=
  tight_data_of four_data tight_slope hx ht l

theorem tight_cell_of (Arg0 : type_of% @sid_column) {p q M j : ℕ} {y a : ℕ → ℤ} (b : TightBoard p q y a)
    (hM : 10*(M+q/496) ≤ q) (hj : j < M) :
    TrioStrip p q (M+q/496) 1 (arcShift q j y) (arcShift q j a) := by
  have lo := b.band.low
  have hi := b.band.high
  have hk : q/10+1 ≤ q := by omega
  have hv : j < q/10+1 := by omega
  have d := Arg0 b.band b.data hk hv
  refine ⟨d.rule,?_,d.step,?_,?_⟩
  · intro r hr;have := d.bit r hr;omega
  · intro r hr hd
    by_cases h : j ≤ r
    · have hj' : j ≤ arcJump p q r := by unfold arcJump;split <;> omega
      have he : arcJump p q r-j = arcJump p q (r-j) := by unfold arcJump;split_ifs <;> omega
      simp only [arcShift,arcSc,arcAt,ite_eq_left h,ite_eq_left hj',one_mul,he]
      exact b.down _ (by omega) (by omega)
    rw [sid_col_base (r:=r) b.data hk hv (by omega)]
    exact (d.bit _ (arc_lt b.band hr)).2.1
  intro r hr he
  simp only [arcShift,arcSc,arcAt,ite_eq_left (show j ≤ r by omega),one_mul,Nat.cast_one]
  exact b.stop _ (by omega) (by omega)

theorem tight_cell {p q M j : ℕ} {y a : ℕ → ℤ} (b : TightBoard p q y a)
    (hM : 10*(M+q/496) ≤ q) (hj : j < M) :
    TrioStrip p q (M+q/496) 1 (arcShift q j y) (arcShift q j a) :=
  tight_cell_of sid_column b hM hj

end Coverage.CoprimeAttack.Fourth
