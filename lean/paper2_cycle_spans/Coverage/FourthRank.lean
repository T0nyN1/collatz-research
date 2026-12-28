import Coverage.FourthWidth
import Coverage.SidAll
import Coverage.TrioData
-- T289 (audit copy): import block pruned; removed: 
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Finset

structure Board (p q : ℕ) (y a : ℕ → ℤ) : Prop where
  band : ArcBand p q
  data : SidData p q 1 y a
  down : ∀ s < q, q+s<p → a (arcJump p q s)≤a s

def Tracks (x q : ℕ) (y a : ℕ → ℤ) : Prop :=
  ∀ i, ∃ r < q, y r = a r * arcOdd x i

theorem four_rank (O : type_of% @sid_order)
    {p q k : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} (d : SidTrace p q k r y a)
    (hd : ∀ i, q+r i<p → a (i+1)≤a i)
    (hq : 306 ≤ q) (hl : 1584*q < 1000*p) (hu : 1000*p < 1586*q) :
    ArcBand p q ∧ ∃ Y A, SidData p q k Y A ∧
      (∀ s < q, q+s<p → A (arcJump p q s)≤A s) ∧
      ∀ i, Y (r i)=y i ∧ A (r i)=a i := by
  have hq' : 0 < q := by omega
  have ht : Set.MapsTo r (range q : Finset ℕ) (range q : Finset ℕ) :=
    fun i _ => mem_range.mpr (d.bound i)
  have hsur := surjOn_of_injOn_of_card_le r ht (O d) le_rfl
  have he (s : ℕ) : ∃ i, i<q ∧ (s<q → r i=s) := by
    by_cases hs : s<q
    · obtain ⟨i,hi,h⟩ := hsur (mem_range.mpr hs)
      exact ⟨i,mem_range.mp hi,fun _ => h⟩
    exact ⟨0,hq',fun h => (hs h).elim⟩
  choose f hf hrf using he
  have hv (i : ℕ) : f (r i)=i%q := by
    apply O d (mem_range.mpr (hf _)) (mem_range.mpr (Nat.mod_lt i hq'))
    rw [d.rp.map_mod_nat,hrf _ (d.bound _)]
  refine ⟨⟨hq,hl,hu,?_⟩,fun s => y (f s),fun s => a (f s),⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro s hs t ht'
    simpa only [hrf s hs,hrf t ht'] using sid_visit d (hf s) (hf t)
  · intro s hs
    have h := d.step (f s)
    rw [hrf s hs] at h
    have hj : r (f s+1) = arcJump p q s := by rw [d.next,hrf s hs]
    simp only [←hj,hv,d.yp.map_mod_nat]
    exact h
  · exact fun s _ => d.pos (f s)
  · intro s _
    have := d.low (f s)
    omega
  · intro s hs h
    exact d.high (f s) (by rwa [hrf s hs])
  · exact fun s _ => d.parity (f s)
  · obtain ⟨i,hi,h0,ha⟩ := d.base
    rw [←h0,hv,d.ap.map_mod_nat,ha]
  · intro s hs hl'
    have hj : r (f s+1) = arcJump p q s := by rw [d.next,hrf s hs]
    change a (f (arcJump p q s)) ≤ a (f s)
    rw [←hj,hv,d.ap.map_mod_nat]
    exact hd _ (by rwa [hrf s hs])
  intro i
  simp only [hv,d.yp.map_mod_nat,d.ap.map_mod_nat,and_self]

theorem four_data_of (T0 : type_of% @arc_turn) (C : type_of% @arc_ticks)
    (L : type_of% @sid_levels) (F0 : type_of% @sid_lift) (R : type_of% @sid_carry)
    (O : type_of% @sid_order) (S : type_of% @fourth_step) (H0 : type_of% @four_width)
    {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    ∃ y a, Board p q y a ∧ Tracks x q y a := by
  obtain ⟨hq,hp,hu,_⟩ := T0 l.bad l.pos l.back l.count
  have hl : q<p := by omega
  have hu' : p<2*q := by omega
  have hs : SidSpan x p q 1 := H0 hx hb l (by omega)
  have c := C l
  obtain ⟨H,h⟩ := L c (by omega) hs
  have d := F0 c h (by omega) hl hu'
  have hd (i : ℕ) (hi : q+arcRank q H i<p) : arcA q H (i+1)≤arcA q H i := by
    have he := (R h hl hu' i).2
    rw [arcDeg,ite_eq_right (by omega)] at he
    have := (S hx hb i).1
    exact pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (by omega : arcBit q H (i+1)≤arcBit q H i)
  obtain ⟨b,y,a,ha,hd',hv⟩ := four_rank O d hd hq hp hu
  refine ⟨y,a,⟨b,ha,hd'⟩,?_⟩
  intro i
  refine ⟨arcRank q H i,d.bound i,?_⟩
  rw [(hv i).1,(hv i).2]
  rfl

theorem four_data {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    ∃ y a, Board p q y a ∧ Tracks x q y a :=
  four_data_of arc_turn arc_ticks sid_levels sid_lift sid_carry sid_order fourth_step four_width hx hb l
end Coverage.CoprimeAttack.Fourth
