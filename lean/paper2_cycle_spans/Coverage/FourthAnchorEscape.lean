import Coverage.FourthAnchorOne
import Coverage.FourthAnchorCover
import Coverage.FourthTightSlope
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct

theorem anchor_bound_of (S : type_of% @sid_small) (C : type_of% @curve_small)
    (P : type_of% @anchor_one) (D : type_of% @anchor_cover)
    {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) (hl : 0 < Sep.delta p q) :
    10^540 < q := by
  apply D b hl
  by_contra! h
  have he := S b.band hl (C b) (by omega)
  rcases he with ⟨rfl,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact P b
  · omega
  omega

theorem anchor_bound {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hl : 0 < Sep.delta p q) : 10^540 < q :=
  anchor_bound_of sid_small curve_small anchor_one anchor_cover b hl

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 1500 in
theorem anchor_room :
    1400+1+(1400+1+8*10^671/3^1400)*(fastPell 1400).1 ≤ 10^540 := by
  decide +kernel

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
theorem anchor_width {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a) (hq : 10^540 < q) :
    8*10^671 < width q y := by
  by_contra! h
  have hm := pell_bound b 1400
  have ht : width q y/3^1400 ≤ 8*10^671/3^1400 := Nat.div_le_div_right h
  have hp := anchor_room
  rw [fast_pell] at hp
  exact hq.not_ge ((hm.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left ht _)) _)).trans hp)

set_option exponentiation.threshold 1500 in
theorem anchor_loop_of (D : type_of% @four_data) (H : type_of% @arc_turn)
    (B : type_of% @anchor_bound) (W : type_of% @anchor_width)
    (U : type_of% @width_upper) (T0 : type_of% @track_back)
    {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    10^540 < q ∧ 4*10^1211 < x := by
  obtain ⟨y,a,b,h⟩ := D hx hb l
  obtain ⟨_,_,_,hl,_⟩ := H l.bad l.pos l.back l.count
  have hq := B b hl
  have hm := W b hq
  have hu := U b
  obtain ⟨i,he⟩ := T0 (arc_ticks l) b h (by have := b.band.size;omega : 0<q)
  rw [b.data.base,one_mul] at he
  have hi := hb i
  have hs : (4:ℤ)*(4*10^1211)=2*10^540*(8*10^671) := by decide +kernel
  have ht := Int.mul_lt_mul_of_pos_left
    (show 8*(10:ℤ)^671 < (width q y:ℤ) by omega)
    (show 0 < 2*(10:ℤ)^540 by positivity)
  have hd := mul_le_mul_of_nonneg_right (show 2*(10:ℤ)^540 ≤ 2*(q:ℤ)-1 by omega)
    (Int.natCast_nonneg (width q y))
  exact ⟨hq,by omega⟩

theorem anchor_loop {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x)
    (l : ArcLoop x p q) : 10^540 < q ∧ 4*10^1211 < x :=
  anchor_loop_of four_data arc_turn anchor_bound anchor_width width_upper track_back hx hb l

theorem anchor_escape_of (Arg0 : type_of% @fourth_loop) (Arg1 : type_of% @anchor_loop) {x : ℕ} (hx : LeastBad x) (h : x ≤ 4*10^1211) :
    ∃ i, 4*x < arcOdd x i := by
  classical
  by_contra! hb
  obtain ⟨p,_,hp,_,hret,_⟩ := Arg0 hx hb
  have e : ∃ t, 0 < t ∧ F t x = x := ⟨p,hp,hret⟩
  let p₀ := Nat.find e
  obtain ⟨hp₀,he⟩ : 0 < p₀ ∧ F p₀ x = x := Nat.find_spec e
  have hm (t : ℕ) (ht : 0 < t) (hl : t < p₀) : F t x ≠ x :=
    fun hh => Nat.find_min e hl ⟨ht,hh⟩
  have l : ArcLoop x p₀ (odds p₀ x) := ⟨hx.1,hp₀,he,rfl,arc_simple he hm⟩
  exact h.not_gt (Arg1 hx hb l).2

theorem anchor_escape {x : ℕ} (hx : LeastBad x) (h : x ≤ 4*10^1211) :
    ∃ i, 4*x < arcOdd x i :=
  anchor_escape_of fourth_loop anchor_loop hx h

end Coverage.CoprimeAttack.Fourth

