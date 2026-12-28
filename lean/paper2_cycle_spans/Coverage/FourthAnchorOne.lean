import Coverage.FourthAnchorTable
import Coverage.SidPeak
import Coverage.SidSmall
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct

theorem anchor_three {u v w : ℤ} (hu : 0<u) (hy : u ≤ 4000000000000)
    (h₁ : 16*v=9*u+7) (h₂ : v%2=1) (h₃ : 2*u=3*w+1) :
    ∃ j ≤ 41666666665, v=2*((18:ℤ)+27*(j:ℕ))+1 := by
  have hs : u%32=1 := by omega
  have ht : u%3=2 := by omega
  have h₄ : 96*((u-65)/96)+65=u := by clear h₁ h₂ h₃;omega
  refine ⟨((u-65)/96).toNat,by omega,?_⟩
  omega

theorem anchor_rel {w x y z a b c d : ℤ}
    (hy : x ≤ 4000000000000) (h0 : a=1)
    (h1 : 4*y=3*x+a) (h2 : 4*z=3*y+b) (h3 : 2*x=3*w+c)
    (h4 : b≤a) (h5 : d≤b) (h6 : c≤a)
    (h7 : 1≤b ∧ b≤2) (h8 : 1≤c ∧ c≤2) (h9 : 1≤d ∧ d≤2)
    (h10 : z%2=2-d) (h11 : 0<x) :
    ∃ j ≤ 41666666665, d=(0:ℕ)+1 ∧ z=d*(2*((18+27*j:ℕ):ℤ)+1) := by
  have eb := le_antisymm (h4.trans_eq h0) h7.1
  have ec := le_antisymm (h6.trans_eq h0) h8.1
  have ed := le_antisymm (h5.trans_eq eb) h9.1
  subst a b c d
  have h : 16*z=9*x+7 := by linear_combination 3*h1+4*h2
  obtain ⟨j,hj,hv⟩ := anchor_three h11 hy h h10 h3
  exact ⟨j,hj,rfl,by rw [one_mul];push_cast;exact hv⟩

theorem anchor_first {y a : ℕ → ℤ} (b : Board 301994 190537 y a)
    (hy : y 0 ≤ 4000000000000) :
    ∃ j ≤ 41666666665, beside y a 158160 (18+27*j) 0 := by
  have h0 := b.data.base
  have h1 := b.data.rule 0 (by decide)
  have h2 := b.data.rule 79080 (by decide)
  have h3 := b.data.rule 111457 (by decide)
  have h4 := b.down 0 (by decide) (by decide)
  have h5 := b.down 79080 (by decide) (by decide)
  have h6 := col_up b (show 111457 < 190537 by decide) (by decide)
  have h7 := b.data.low 79080 (by decide)
  have h8 := b.data.low 111457 (by decide)
  have h9 := b.data.low 158160 (by decide)
  have h10 := (b.data.parity 158160 (by decide)).1
  have h11 := b.data.pos 0 (by decide)
  change 4*y 79080=3*y 0+a 0 at h1
  change 4*y 158160=3*y 79080+a 79080 at h2
  change 2*y 0=3*y 111457+a 111457 at h3
  change a 79080≤a 0 at h4
  change a 158160≤a 79080 at h5
  change a 111457≤a 0 at h6
  exact anchor_rel hy h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

theorem anchor_peak_of (D : type_of% @arc_brackets) (P : type_of% @sid_peak)
    {y a : ℕ → ℤ} (b : Board 301994 190537 y a) : y 0 ≤ 4000000000000 := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := D
  norm_num [Sep.delta] at ha hb hc hd
  have h : 64 ≤ 1000000000*Sep.delta 301994 190537 := by
    norm_num [Sep.delta]
    linarith only [ha,hb,hc,hd]
  obtain ⟨X,hx,hm⟩ := P b.band b.data
  obtain ⟨h₁,h₂⟩ := hm 0 (by decide)
  have hp : 0 ≤ X := (show 0 ≤ (y 0:ℝ) by exact_mod_cast h₁.le).trans h₂
  norm_num only [Nat.cast_ofNat] at hx
  exact_mod_cast (show (y 0:ℝ) ≤ 4000000000000 by
    linarith only [hx,h₂,mul_le_mul_of_nonneg_right h hp])

theorem anchor_peak {y a : ℕ → ℤ} (b : Board 301994 190537 y a) :
    y 0 ≤ 4000000000000 := anchor_peak_of arc_brackets sid_peak b

theorem anchor_contra (K : type_of% @anchor_sieve_false) {p q r v b m n z : ℕ}
    {y a : ℕ → ℤ} (B : Board p q y a) (hr : r<q) (hb : b%2=1)
    (T0 : anchorSieve p q n r v b m z=true)
    (h : ∃ j ≤ m, beside y a r (v+b*j) z) : False := by
  obtain ⟨j,hj,he⟩ := h
  have := K B n hr hb hj he
  exact Bool.noConfusion (this.symm.trans T0)

theorem anchor_one_of (T0 : type_of% @anchor_table) (K : type_of% @anchor_sieve_false)
    (P : type_of% @anchor_peak) {y a : ℕ → ℤ} (b : Board 301994 190537 y a) : False := by
  exact anchor_contra K b (by decide) (by decide) T0 (anchor_first b (P b))

theorem anchor_one {y a : ℕ → ℤ} (b : Board 301994 190537 y a) : False :=
  anchor_one_of anchor_table anchor_sieve_false anchor_peak b

end Coverage.CoprimeAttack.Fourth

