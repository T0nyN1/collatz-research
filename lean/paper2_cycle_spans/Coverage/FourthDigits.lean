import Coverage.FourthWords
import Coverage.SidDiv
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Finset

def raw (q j : ℕ) (a : ℕ → ℤ) (r : ℕ) :=
  a (arcAt q (j+1) r)-a (arcAt q j r)

def subcol (q j : ℕ) (a : ℕ → ℤ) (r : ℕ) :=
  arcShift q (j+1) a r-arcShift q j a r

def letter (p q j : ℕ) (a : ℕ → ℤ) (i : ℕ) :=
  raw q j a (sidBack p q (i+1))

def blocked (p q t : ℕ) := (range (t+1)).image (sidBack p q)

def room (p q t : ℕ) := range q \ blocked p q t

theorem room_ok {p q t j : ℕ} (hj : j ∈ room p q t) :
    j < q ∧ ∀ i ≤ t, sidBack p q i ≠ j := by
  simp only [room,blocked,mem_sdiff,mem_range,mem_image,not_exists,not_and] at hj
  exact ⟨hj.1,fun i hi => hj.2 i (by omega)⟩

theorem raw_bound {p q j r : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hj : j < q) (hr : r < q) : -1 ≤ raw q j a r ∧ raw q j a r ≤ 1 := by
  have := b.data.low _ (arc_at_lt (by omega : j+1 ≤ q) hr)
  have := b.data.low _ (arc_at_lt hj.le hr)
  unfold raw
  omega

theorem col_jump {p q j r : ℕ} (b : ArcBand p q) (hj : j ≤ q) (hr : r < q) :
    arcAt q j (arcJump p q r) = arcJump p q (arcAt q j r) := by
  have := b.low
  have := b.high
  unfold arcAt arcJump
  split_ifs <;> omega

theorem col_pair {p q j r : ℕ} (b : ArcBand p q) (hj : j < q) (hr : r < q)
    (he : r ≠ j) (hf : arcJump p q r ≠ j) :
    (p ≤ q+arcAt q (j+1) r ↔ p ≤ q+arcAt q j r) := by
  have := b.low
  have := b.high
  unfold arcAt
  unfold arcJump at hf
  split_ifs at * <;> omega

theorem col_up {p q s : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hs : s < q) (hd : p ≤ q+s) : a s ≤ a (arcJump p q s) := by
  have hq := b.band.size
  have h := (sid_column b.band b.data (by omega) (by decide : 0 < 1)).step s hs hd
  simpa [arcShift,arcAt,arcSc] using h

theorem raw_step {p q j r : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hj : j < q) (hr : r < q) (he : r ≠ j) (hf : arcJump p q r ≠ j) :
    -1 ≤ raw q j a (arcJump p q r)-raw q j a r ∧
    raw q j a (arcJump p q r)-raw q j a r ≤ 1 := by
  have hl := arc_at_lt (by omega : j+1 ≤ q) hr
  have hu := arc_at_lt hj.le hr
  have := b.data.low _ hl
  have := b.data.low _ hu
  have := b.data.low _ (arc_lt b.band hl)
  have := b.data.low _ (arc_lt b.band hu)
  have ha := col_pair b.band hj hr he hf
  unfold raw
  rw [col_jump b.band (by omega : j+1 ≤ q) hr,col_jump b.band hj.le hr]
  by_cases h : p ≤ q+arcAt q j r
  · have := col_up b hl (ha.mpr h)
    have := col_up b hu h
    omega
  have := b.down _ hl (by omega)
  have := b.down _ hu (by omega)
  omega

theorem allowed {p q t j : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hj : j ∈ room p q t) : encode t (letter p q j a) ∈ words t := by
  obtain ⟨hj,hs⟩ := room_ok hj
  apply word_mem
  · intro i _
    exact raw_bound b hj (sid_back_lt b.band _)
  intro i hi
  have he := (sid_back_step b.band (i+1)).1
  have hc := raw_step b hj (sid_back_lt b.band (i+1+1)) (hs _ (by omega))
    (by rw [he];exact hs _ (by omega))
  rw [he] at hc
  exact hc

end Coverage.CoprimeAttack.Fourth
