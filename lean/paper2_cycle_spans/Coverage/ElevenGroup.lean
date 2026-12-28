import Coverage.ElevenNext
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

def elevenSeven (i : ℕ) := ringLong ⟨i%3,by omega⟩
def elevenLong (j : ℕ) :=
  if j=0 then 243*251+256*251 else elevenTen (j-1)
def elevenC (i : ℕ) :=
  if i<3 then 243*elevenSeven i+2048*251
  else 59049*elevenSeven i+2048*elevenLong ((i-3)/3)

def elevenP (i : ℕ) := if i<3 then 19 else 27
def elevenQ (i : ℕ) := if i<3 then 12 else 17

structure ElevenMove (i u v : ℕ) : Prop where
  cap : i<66
  hit : F (elevenP i) u=v
  weight : odds (elevenP i) u=elevenQ i
  line : 2^elevenP i*v=3^elevenQ i*u+elevenC i

structure ElevenHead (x a : ℕ) : Prop extends RingDoor x a where
  cut : 16*2187*a≤2048*(27*x+2)

theorem eleven_head {x a b : ℕ} (ha : RingDoor x a) (hb : RingDoor x b) (h : RingSeven a b) :
    ElevenHead x a := by
  obtain ⟨k,hk⟩ := h.line
  have := hb.high
  exact ⟨ha,by omega⟩

theorem eleven_seven_label (k : Fin 3) (i : ℕ) (hi : i%3=k.val) :
    elevenSeven i=ringLong k := by
  unfold elevenSeven
  congr 1
  exact Fin.ext hi

theorem eleven_small {a b c : ℕ} (h : RingSeven a b) (g : RingFive b c) :
    ∃ i, ElevenMove i a c := by
  obtain ⟨k,hk⟩ := h.line
  refine ⟨k.val,?_,?_,?_,?_⟩
  · omega
  · rw [elevenP,ite_eq_left k.isLt,show 19=11+8 by rfl,addF,h.hit,g.hit]
  · rw [elevenP,elevenQ,ite_eq_left k.isLt,ite_eq_left k.isLt,show 19=11+8 by rfl,odds_add,
      h.hit,h.weight,g.weight]
  · rw [elevenP,elevenQ,elevenC,ite_eq_left k.isLt,ite_eq_left k.isLt,ite_eq_left k.isLt,
      eleven_seven_label k _ (Nat.mod_eq_of_lt k.isLt)]
    have := g.line
    omega

theorem eleven_big {a b c : ℕ} (h : RingSeven a b)
    (g : ElevenTen b c ∨ ∃ v, RingFive b v ∧ RingFive v c) :
    ∃ i, ElevenMove i a c := by
  obtain ⟨k,hk⟩ := h.line
  have aux : ∃ j≤20, F 16 b=c ∧ odds 16 b=10 ∧ 65536*c=59049*b+elevenLong j := by
    rcases g with t|⟨v,hu,hv⟩
    · obtain ⟨j,hj⟩ := t.line
      exact ⟨j.val+1,by omega,t.hit,t.weight,by simpa [elevenLong] using hj⟩
    refine ⟨0,by decide,?_,?_,?_⟩
    · rw [show 16=8+8 by rfl,addF,hu.hit,hv.hit]
    · rw [show 16=8+8 by rfl,odds_add,hu.hit,hu.weight,hv.weight]
    simp only [elevenLong,ite_true]
    have := hu.line
    have := hv.line
    omega
  obtain ⟨j,hj,hf,ho,hl⟩ := aux
  let i := 3+3*j+k.val
  have hi : ¬ i<3 := by unfold i;omega
  have hm : i%3=k.val := by unfold i;omega
  have hd : (i-3)/3=j := by unfold i;omega
  refine ⟨i,?_,?_,?_,?_⟩
  · unfold i;omega
  · rw [elevenP,ite_eq_right hi,show 27=11+16 by rfl,addF,h.hit,hf]
  · rw [elevenP,elevenQ,ite_eq_right hi,ite_eq_right hi,show 27=11+16 by rfl,odds_add,h.hit,h.weight,ho]
  · rw [elevenP,elevenQ,elevenC,ite_eq_right hi,ite_eq_right hi,ite_eq_right hi,
      eleven_seven_label k _ hm,hd]
    omega

theorem eleven_ten_bound {u v : ℕ} (h : ElevenTen u v) : 65536*v≤59049*u+222935 := by
  have H : ∀ i : Fin 20, elevenTen i.val≤222935 := by decide +kernel
  obtain ⟨i,hi⟩ := h.line
  have := H i
  omega

theorem eleven_pair {x a b c : ℕ} (hx : 196608≤x)
    (ha : RingDoor x a) (hc : RingDoor x c)
    (h : RingFive a b ∨ ElevenTen a b) (k : RingFive b c ∨ ElevenTen b c) :
    RingFive a b ∧ RingFive b c := by
  rcases h with h|h <;>rcases k with k|k
  · exact ⟨h,k⟩
  · linarith only [hx,ha.high,hc.low,h.line,eleven_ten_bound k]
  · linarith only [hx,ha.high,hc.low,eleven_ten_bound h,k.line]
  linarith only [hx,ha.high,hc.low,eleven_ten_bound h,eleven_ten_bound k]

theorem eleven_third_of (B : type_of% @ring_no_fives)
    {x a b c d : ℕ} (hx : 196608≤x) (ha : RingDoor x a) (hb : RingDoor x b)
    (hc : RingDoor x c) (hd : RingDoor x d)
    (h : RingFive a b ∨ ElevenTen a b) (k : RingFive b c ∨ ElevenTen b c)
    (l : ElevenEdge c d) : RingSeven c d := by
  rcases l with l|l
  · exact l
  obtain ⟨m,n⟩ := eleven_pair hx ha hc h k
  exact (B hx ha hd m n (eleven_pair hx hb hd k l).2).elim

theorem eleven_group_of (B : type_of% @ring_no_fives) (U : type_of% @ring_no_sevens)
    {x a b c d r : ℕ} (hx : 196608≤x) (ha : RingDoor x a) (hb : RingDoor x b)
    (hc : RingDoor x c) (hd : RingDoor x d) (hr : RingDoor x r)
    (h : RingSeven a b) (k : ElevenEdge b c) (l : ElevenEdge c d) (t : ElevenEdge d r) :
    (∃ i, ElevenMove i a c ∧ RingSeven c d) ∨ (∃ i, ElevenMove i a d ∧ RingSeven d r) := by
  have g := Or.resolve_left k (U ha hc h)
  rcases l with hl|hl
  · obtain ⟨i,hi⟩ := (show ∃ i, ElevenMove i a c from
      g.elim (eleven_small h) (fun e => eleven_big h (.inl e)))
    exact .inl ⟨i,hi,hl⟩
  obtain ⟨h₁,h₂⟩ := eleven_pair hx hb hd g hl
  obtain ⟨i,hi⟩ := eleven_big h (.inr ⟨_,h₁,h₂⟩)
  exact .inr ⟨i,hi,eleven_third_of B hx hb hc hd hr g hl t⟩

theorem eleven_group {x a b c d r : ℕ} (hx : 196608≤x) (ha : RingDoor x a) (hb : RingDoor x b)
    (hc : RingDoor x c) (hd : RingDoor x d) (hr : RingDoor x r)
    (h : RingSeven a b) (k : ElevenEdge b c) (l : ElevenEdge c d) (t : ElevenEdge d r) :
    (∃ i, ElevenMove i a c ∧ RingSeven c d) ∨ (∃ i, ElevenMove i a d ∧ RingSeven d r) :=
  eleven_group_of ring_no_fives ring_no_sevens hx ha hb hc hd hr h k l t

end
end Coverage.Direct
