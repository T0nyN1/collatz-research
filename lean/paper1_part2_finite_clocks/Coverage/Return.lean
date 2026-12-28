import Coverage.Point
namespace Coverage
open Collatz InverseBudget Finset

theorem loop_count {p y : ℕ} (h : orbit T p y = y) (i : ℕ) :
    orbit T (i*p) y = y ∧ odds (i*p) y = i*odds p y := by
  induction i with
  | zero => simp [odds]
  | succ i ih =>
    rw [Nat.succ_mul,odds_join,orbit_join,ih.1,h,ih.2,Nat.succ_mul]
    simp

theorem cycle_of (F : type_of% @fiber) :
    ∀ {y : ℕ}, 5 ≤ y → y%2 = 1 → Returns y →
      ∃ j n : ℕ, ∀ L : ℕ, ∃ S : Finset (ℕ × ℕ),
        (∀ u ∈ S, Detect y j n u) ∧ S.card = L := by
  intro y hy ho hp
  obtain ⟨p,hp,hr⟩ := hp
  have hk : 0 < odds p y := by
    cases p with
    | zero => omega
    | succ p => rw [odds_first,ho]; omega
  obtain ⟨s,_,_,_,hf⟩ := F hy
  let j := 18*s
  let n := 12*s
  have hh (i : ℕ) : ∃ q, Probe y ((i+1)*p) j n q := by
    obtain ⟨U,hU,hc,_⟩ := hf ((i+1)*p)
    have hne : U.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero] at hc
      exact (by positivity : 0 < (3:ℕ)^(12*s)).not_ge hc
    obtain ⟨q,hq⟩ := hne
    exact ⟨q,hU q hq⟩
  choose q hq using hh
  let g := fun i => ((i+1)*odds p y,q i)
  refine ⟨j,n,?_⟩
  intro L
  refine ⟨(range L).image g,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨h1,h2⟩ := loop_count hr (i+1)
    exact ⟨y,(i+1)*p,hy,ho,by positivity,h1,h2,hq i⟩
  · rw [card_image_of_injOn,card_range]
    intro a _ b _ he
    have heq : (a+1)*odds p y = (b+1)*odds p y := congrArg Prod.fst he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hk heq)

theorem cycle {y : ℕ} (hy : 5 ≤ y) (ho : y%2 = 1) (hp : Returns y) :
    ∃ j n : ℕ, ∀ L : ℕ, ∃ S : Finset (ℕ × ℕ),
      (∀ u ∈ S, Detect y j n u) ∧ S.card = L :=
  cycle_of fiber hy ho hp

theorem return_of (P : type_of% @point) (C : type_of% @cycle) :
    ∀ {y : ℕ}, 5 ≤ y → y%2 = 1 →
      (Returns y ↔ ∃ j n : ℕ, ∃ S : Finset (ℕ × ℕ),
        (∀ u ∈ S, Detect y j n u) ∧ 3*3^n ≤ S.card) := by
  intro y hy ho
  constructor
  · intro h
    obtain ⟨j,n,hc⟩ := C hy ho h
    obtain ⟨S,hs,he⟩ := hc (3*3^n)
    exact ⟨j,n,S,hs,he.ge⟩
  · rintro ⟨j,n,S,hs,hc⟩
    by_contra h
    exact hc.not_gt (P h hs)

theorem return_iff {y : ℕ} (hy : 5 ≤ y) (ho : y%2 = 1) :
    Returns y ↔ ∃ j n : ℕ, ∃ S : Finset (ℕ × ℕ),
      (∀ u ∈ S, Detect y j n u) ∧ 3*3^n ≤ S.card :=
  return_of point cycle hy ho

end Coverage
