import Coverage.FourthLimit
import Coverage.TrioFinite
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Coverage.RayAttack.Large

def fastPell : ℕ → ℕ × ℕ
  | 0 => (1,3)
  | n+1 => let p:=fastPell n; (p.2,2*p.2+p.1)

theorem fast_pell (n : ℕ) : fastPell n=(pell n,pell (n+1)) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [fastPell,ih];rfl

def AnchorCertificate (m k Q R C t : ℕ) :=
  Q.Coprime (Q+R) ∧ k<Q ∧ 0<C ∧ 100*(Q+k)≤69*C ∧
  C*(R*(low2+3800+1)+Q) ≤ scale+C*Q*low3 ∧
  C*(Q*(low3+2500+1)+R) ≤ scale+C*R*low2 ∧
  t+1+(t+1+(614*C/918)/3^t)*(fastPell t).1 < m

theorem anchor_interval_of (L : type_of% @width_delta) (P : type_of% @pell_bound)
    (D : type_of% @delta_bound) (W : type_of% @windows) (H : type_of% @arc_det)
    {m k Q R C t p q : ℕ} {y a : ℕ → ℤ} (c : AnchorCertificate m k Q R C t)
    (b : Board p q y a) (hl : 0<Sep.delta p q) (hm : m≤q) : k<q := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := c
  have he := D (by decide +kernel : 0<scale) W.1 W.2 h₅ h₆
  have hg := H h₁ h₂ h₃ h₄ he
  by_contra! hk
  have hu := hg p q (by have := b.band.size;omega) hk
  rw [abs_of_pos hl] at hu
  have hw : width q y ≤ 614*C/918 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<918)).mpr
    exact_mod_cast (show (width q y:ℝ)*918 ≤ 614*C by
      linarith only [mul_le_mul_of_nonneg_right (L b hl) (Nat.cast_nonneg C),
        mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (width q y))])
  have hp := P b t
  rw [fast_pell] at h₇
  have ht : width q y/3^t ≤ (614*C/918)/3^t := Nat.div_le_div_right hw
  exact (h₇.trans_le hm).not_ge (hp.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left ht _)) _))

theorem anchor_interval {m k Q R C t p q : ℕ} {y a : ℕ → ℤ}
    (c : AnchorCertificate m k Q R C t)
    (b : Board p q y a) (hl : 0<Sep.delta p q) (hm : m≤q) : k<q :=
  anchor_interval_of width_delta pell_bound delta_bound windows arc_det c b hl hm

end Coverage.CoprimeAttack.Fourth

