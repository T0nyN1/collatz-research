import Coverage.FourthPowerWidth
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct

theorem power_position {x m q : ℕ} (hp : 0<q) (hw : 4^25*q^31 < m^25)
    (hx : q*m ≤ 4*x) : q^56 < x^25 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=4^25)
  calc
    _ = q^25*(4^25*q^31) := by ring
    _ < q^25*m^25 := Nat.mul_lt_mul_of_pos_left hw (by positivity)
    _ ≤ _ := by rw [←mul_pow,←mul_pow];exact Nat.pow_le_pow_left hx _

theorem power_log {m q : ℕ} {d : ℝ} (hl : 0<d) (hw : 4^25*q^31 < m^25)
    (hu : 918*d*m ≤ 614) : (5*d)^25*(q:ℝ)^31 < 1 := by
  have hp : 5*d*m ≤ 4 := by linarith
  have h : (4:ℝ)^25*q^31 < (m:ℝ)^25 := by exact_mod_cast hw
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (4:ℝ)^25 by positivity)
  rw [mul_one]
  calc
    _ = (5*d)^25*(4^25*q^31) := by ring
    _ < (5*d)^25*(m:ℝ)^25 := mul_lt_mul_of_pos_left h (by positivity)
    _ ≤ _ := by rw [←mul_pow];exact pow_le_pow_left₀ (by positivity) hp _

theorem power_loop_of (D : type_of% @four_data) (H : type_of% @arc_turn)
    (B : type_of% @anchor_bound) (W : type_of% @fourth_power_width)
    (U : type_of% @width_upper) (T0 : type_of% @track_back)
    (L : type_of% @width_delta)
    {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    q^56 < x^25 ∧ (5*Sep.delta p q)^25*(q:ℝ)^31 < 1 := by
  obtain ⟨y,a,b,h⟩ := D hx hb l
  obtain ⟨_,_,_,hl,_⟩ := H l.bad l.pos l.back l.count
  have hq : 0 < q := by have := b.band.size;omega
  have hm := W b (B b hl)
  have hu := U b
  obtain ⟨i,he⟩ := T0 (arc_ticks l) b h hq
  rw [b.data.base,one_mul] at he
  have hi := hb i
  have hh := mul_le_mul_of_nonneg_right (show (q:ℤ) ≤ 2*(q:ℤ)-1 by omega)
    (Int.natCast_nonneg (width q y))
  have hc : q*width q y ≤ 4*x := by
    exact_mod_cast (show (q:ℤ)*(width q y:ℤ) ≤ 4*(x:ℤ) by omega)
  exact ⟨power_position hq hm hc,power_log hl hm (L b hl)⟩

theorem power_loop {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    q^56 < x^25 ∧ (5*Sep.delta p q)^25*(q:ℝ)^31 < 1 :=
  power_loop_of four_data arc_turn anchor_bound fourth_power_width
    width_upper track_back width_delta hx hb l

end Coverage.CoprimeAttack.Fourth

