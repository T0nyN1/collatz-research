import Coverage.TrioCell
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem trio_zero {p q M r : ℕ} {f g u v : ℕ → ℤ}
    (b : ArcBand p q) (hM : 10*M≤q)
    (x : TrioStrip p q M 3 f g) (y : TrioStrip p q M 3 u v)
    (hr : r<q) (he : f r=u r) :
    g r=v r ∧ f (arcJump p q r)=u (arcJump p q r) := by
  have lo := b.low
  have hi := b.high
  have ha := x.rule r hr
  have hb := y.rule r hr
  have hx := x.bound r hr
  have hy := y.bound r hr
  rw [arcFac] at ha hb
  split_ifs at ha hb with hd
  · by_cases h : p+M≤q+r
    · have := x.endval r hr h
      have := y.endval r hr h
      omega
    let s := arcJump p q r
    let t := arcJump p q s
    let z := arcJump p q t
    have hs : s<q := arc_lt b hr
    have ht : t<q := arc_lt b hs
    have hz : z<q := arc_lt b ht
    have hs' : q+s<p := by unfold s arcJump;split <;> omega
    have ht' : q+t<p := by
      have hu : s<M := by unfold s arcJump;split <;> omega
      unfold t arcJump;split <;> omega
    have hz' : p+M≤q+z := by
      have hu : 2*q-p≤t := by unfold t arcJump;split <;> omega
      unfold z arcJump;split <;> omega
    have step (i) (h₁ : i<q) (h₂ : q+i<p) :
        4*f (arcJump p q i)=3*f i+g i ∧ 4*u (arcJump p q i)=3*u i+v i := by
      simpa only [arcFac,ite_eq_right h₂.not_ge] using And.intro (x.rule i h₁) (y.rule i h₁)
    have h₁ := step s hs hs'
    have h₂ := step t ht ht'
    have h₃ := x.rule z hz
    have h₄ := y.rule z hz
    rw [arcFac,ite_eq_left (show p≤q+z by omega),x.endval z hz hz'] at h₃
    rw [arcFac,ite_eq_left (show p≤q+z by omega),y.endval z hz hz'] at h₄
    have := x.up r hr hd
    have := y.up r hr hd
    have := x.down s hs hs'
    have := y.down s hs hs'
    have := x.bound s hs
    have := y.bound s hs
    have := x.bound t ht
    have := y.bound t ht
    have hforce {a b c d e f g h j k : ℤ}
        (ab : 3≤a ∧ a≤6) (ab' : 3≤b ∧ b≤6) (ac : a≤c) (bd : b≤d)
        (cd : 3≤c ∧ c≤6) (dd : 3≤d ∧ d≤6) (dd' : f≤d) (ee : 3≤e ∧ e≤6)
        (ff : 3≤f ∧ f≤6) (h₁ : 2*g=a-b) (h₂ : 4*h=3*g+c-d)
        (h₃ : 4*j=3*h+e-f) (h₄ : 2*k=3*j) : g≤0 := by
      by_contra! hg
      have g1 : g=1 := by omega
      have cr : 2≤4*h ∧ 4*h≤6 := by omega
      have h1 : h=1 := by omega
      have df : d≤5 := by omega
      have jr : 1≤4*j ∧ 4*j≤6 := by omega
      have j1 : j=1 := by omega
      omega
    have hh : f s≤u s :=
      sub_nonpos.mp (hforce (x.bound r hr) (y.bound r hr) (x.up r hr hd) (y.up r hr hd)
        (x.bound s hs) (y.bound s hs) (y.down s hs hs') (x.bound t ht) (y.bound t ht)
        (g:=f s-u s) (h:=f t-u t) (j:=f z-u z) (k:=f (arcJump p q z)-u (arcJump p q z))
        (by unfold s;omega) (by unfold t s at *;omega) (by unfold z t at *;omega) (by omega))
    have hh' : u s≤f s :=
      sub_nonpos.mp (hforce (y.bound r hr) (x.bound r hr) (y.up r hr hd) (x.up r hr hd)
        (y.bound s hs) (x.bound s hs) (x.down s hs hs') (y.bound t ht) (x.bound t ht)
        (g:=u s-f s) (h:=u t-f t) (j:=u z-f z) (k:=u (arcJump p q z)-f (arcJump p q z))
        (by unfold s;omega) (by unfold t s at *;omega) (by unfold z t at *;omega) (by omega))
    unfold s at hh hh'
    omega
  omega
end
end Coverage.Direct
