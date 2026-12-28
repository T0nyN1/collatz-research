import Coverage.SidWindow
import Coverage.SidShort
import Coverage.SidMiddle
import Coverage.SidLong
import Coverage.SidSmall
import Coverage.SidLarge
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem sid_exhaust_of (R : type_of% @sid_root_data) (W : type_of% @sid_window)
    (L : type_of% @sid_large) (S : type_of% @sid_small)
    (J : type_of% @sid_short) (M : type_of% @sid_middle) (T0 : type_of% @sid_long)
    (P : type_of% @sid_pair)
    {x p q k : ℕ} (l : ArcLoop x p q) (h : 0 < k) (hk : k ≤ q) (ht : SidSpan x p q k)
    (hn : q ≤ 50*k) (hq : q ≤ 10^27) : False := by
  obtain ⟨b,hl,_,y,a,d⟩ := R l h ht
  have hq' := b.size
  obtain ⟨hc,hs⟩ := W l h hk ht
  have hd : (q:ℝ)^2*Sep.delta p q < 72000000 := by
    have h₁ : (q:ℝ) ≤ 50*k := by exact_mod_cast hn
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg q) h₁ 3) hl.le
    have h₃ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    apply lt_of_mul_lt_mul_left _ h₃.le
    linarith only [h₂,hc]
  have hspec := S b hl (hs (by omega)) (L hl hd hq)
  have he : SidTarget p q := by
    rcases hspec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact J
    · exact M
    exact T0
  obtain ⟨η,e⟩ := arc_root_ex (show 0 < q by omega)
  obtain ⟨i,j,m,n,hi,hj,hm,hn',ho,hp⟩ := he η e
  exact hp.not_ge (P b d e hk (by omega : i < k) (by omega : j < k)
    (by omega : m < k) (by omega : n < k) ho)

theorem sid_exhaust {x p q k : ℕ} (l : ArcLoop x p q) (h : 0 < k)
    (hk : k ≤ q) (ht : SidSpan x p q k) (hn : q ≤ 50*k) (hq : q ≤ 10^27) : False :=
  sid_exhaust_of sid_root_data sid_window sid_large sid_small sid_short sid_middle
    sid_long sid_pair l h hk ht hn hq
end
end Coverage.Direct
