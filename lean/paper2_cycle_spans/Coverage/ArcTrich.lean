import Coverage.ArcPairs
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem arc_spread {p q : ℕ} (b : ArcBand p q) (P Q : ℕ → Prop)
    (h : ∀ r, ArcHigh p q r → P r →
      let x := arcJump p q r
      let z := arcJump p q x
      let t := arcJump p q z
      Q r ∧ Q x ∧ ((ArcHigh p q z ∧ P z) ∨ (Q z ∧ ArcHigh p q t ∧ P t)))
    {r : ℕ} (hr : ArcHigh p q r) (hp : P r) : ∀ s < q, Q s := by
  intro s hs
  obtain ⟨n,hnq,hn⟩ := b.reach r hr.1 s hs
  rw [←hn]
  clear hn hnq
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    obtain ⟨hr',hx',hh⟩ := h r hr hp
    match n with
    | 0 => exact hr'
    | 1 => exact hx'
    | m+2 =>
      rw [Function.iterate_add_apply]
      rcases hh with ⟨hz,hz'⟩|⟨hz,ht,ht'⟩
      · exact ih m (by omega) hz hz'
      cases m with
      | zero => exact hz
      | succ m =>
        rw [Function.iterate_succ_apply]
        exact ih m (by omega) ht ht'

def arcLow (R k : ℤ) : Prop := if R≤4 then k=0 else -2 ≤ k ∧ k ≤ 2

def ArcSmall (p q : ℕ) (R : ℤ) (u : ℕ → ℤ) :=
  ∀ s < q, (p ≤ q+s → arcLow R (u s)) ∧ (R=3 → u s=0)

private theorem arc_step_small {R i y x z A B : ℤ} (hR : R=3 ∨ R=4 ∨ R=6)
    (ha : -R ≤ A ∧ A ≤ R) (hb : -R ≤ B ∧ B ≤ R)
    (hi : i=2*(i/2)) (hx : x=3*(i/2)) (hz : 4*z=3*x+A)
    (hl : arcLow R i) (hy : y=2*(y/2))
    (h : 8*(y/2)=9*(i/2)+A ∨ 32*(y/2)=27*(i/2)+3*A+4*B) :
    arcLow R y ∧ (R=3 → x=0) ∧ (R=3 → z=0 ∨ 8*(y/2)=9*(i/2)+A) := by
  unfold arcLow at *
  rcases hR with hR|hR|hR <;> subst R <;> norm_num at * <;> omega

set_option maxHeartbeats 2000000 in
theorem arc_trich_of (D : type_of% @arc_pairs) {p q : ℕ} {u v : ℕ → ℤ} {R : ℤ}
    (b : ArcBand p q) (d : ArcSignal p q R u v) (hR : R=3 ∨ R=4 ∨ R=6) :
    (∀ r < q, 0 < u r) ∨ (∀ r < q, u r < 0) ∨ ArcSmall p q R u := by
  by_cases hh : ∃ r, ArcHigh p q r ∧ arcLow R (u r)
  · right; right
    obtain ⟨r,hr,hl⟩ := hh
    apply arc_spread b (fun s => arcLow R (u s))
      (fun s => (p ≤ q+s → arcLow R (u s)) ∧ (R=3 → u s=0)) _ hr hl
    intro s hs hu x z t
    simp only [t,z,x]
    obtain ⟨hx,hz,hx',hi,he,hw,hb⟩ := D b d hs
    have ha := d.bound _ hx
    have hc := d.bound _ hz
    have h0 : R=3 → u s=0 := by intro h;simpa [arcLow,h] using hu
    refine ⟨⟨fun _ => hu,h0⟩,⟨fun k => (hx' k).elim,?_⟩,?_⟩
    · intro h;have := h0 h;omega
    rcases hb with ⟨_,hsz,hy,he'⟩|⟨_,hn,hst,hy,he'⟩
    · have hh := arc_step_small hR ha hc hi he hw hu hy (Or.inl he')
      exact Or.inl ⟨hsz,hh.1⟩
    have hh := arc_step_small hR ha hc hi he hw hu hy (Or.inr he')
    refine Or.inr ⟨⟨fun k => (hn k).elim,?_⟩,hst,hh.1⟩
    intro h
    have h1 := h0 h
    have h2 := hh.2.1 h
    omega
  push Not at hh
  have hlarge : ∀ r, ArcHigh p q r → (R≤4 ∧ u r ≠ 0) ∨ (R=6 ∧ (u r < -2 ∨ 2 < u r)) := by
    intro r hr
    have hv := hh r hr
    unfold arcLow at hv
    rcases hR with h|h|h <;> subst R <;> simp at * <;> omega
  have hr : ArcHigh p q (p-q) := by
    have := b.low
    have := b.high
    unfold ArcHigh
    omega
  have hn := hlarge _ hr
  rcases show 0 < u (p-q) ∨ u (p-q) < 0 from by omega with h0|h0
  · left
    apply arc_spread b (fun s => 0 < u s) (fun s => 0 < u s) _ hr h0
    intro s hs hu x z t
    simp only [t,z,x]
    obtain ⟨hx,hz,_,hi,he,hw,hb⟩ := D b d hs
    have ha := d.bound _ hx
    have hc := d.bound _ hz
    have hk := hlarge s hs
    refine ⟨hu,by omega,?_⟩
    rcases hb with ⟨_,hsz,hy,he'⟩|⟨_,_,hst,hy,he'⟩
    · exact Or.inl ⟨hsz,by omega⟩
    exact Or.inr ⟨by omega,hst,by omega⟩
  · right; left
    apply arc_spread b (fun s => u s < 0) (fun s => u s < 0) _ hr h0
    intro s hs hu x z t
    simp only [t,z,x]
    obtain ⟨hx,hz,_,hi,he,hw,hb⟩ := D b d hs
    have ha := d.bound _ hx
    have hc := d.bound _ hz
    have hk := hlarge s hs
    refine ⟨hu,by omega,?_⟩
    rcases hb with ⟨_,hsz,hy,he'⟩|⟨_,_,hst,hy,he'⟩
    · exact Or.inl ⟨hsz,by omega⟩
    exact Or.inr ⟨by omega,hst,by omega⟩

theorem arc_trich {p q : ℕ} {u v : ℕ → ℤ} {R : ℤ}
    (b : ArcBand p q) (d : ArcSignal p q R u v) (hR : R=3 ∨ R=4 ∨ R=6) :
    (∀ r < q, 0 < u r) ∨ (∀ r < q, u r < 0) ∨ ArcSmall p q R u :=
  arc_trich_of arc_pairs b d hR
end
end Coverage.Direct
