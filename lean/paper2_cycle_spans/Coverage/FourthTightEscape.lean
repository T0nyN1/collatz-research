import Coverage.FourthTightHuge
import Coverage.TrioStop
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Coverage.RayAttack.Large

theorem tight_small_of (C : type_of% @sid_cube) (S : type_of% @sid_square)
    (V : type_of% @trio_finite) (L : type_of% @sid_large) (H : type_of% @sid_small)
    (J : type_of% @sid_short) (B : type_of% @sid_middle) (T0 : type_of% @sid_long)
    (P : type_of% @sid_pair)
    {p q : ℕ} {y a : ℕ → ℤ} (b : TightBoard p q y a)
    (hq : q ≤ 10^540) (hl : 0 < Sep.delta p q) : False := by
  have hq' := b.band.size
  let k := q/10+1
  have hk : k ≤ q := by unfold k;omega
  have hs : 3 ≤ k := by unfold k;omega
  have hn : q ≤ 50*k := by unfold k;omega
  have hc := C b.band b.data hk hl hs
  have hd : (q:ℝ)^2*Sep.delta p q < 72000000 := by
    have h₁ : (q:ℝ) ≤ 50*k := by exact_mod_cast hn
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg q) h₁ 3) hl.le
    have h₃ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    apply lt_of_mul_lt_mul_left _ h₃.le
    change (k:ℝ)^3*Sep.delta p q < 576*q at hc
    linarith only [h₂,hc]
  have hspec := H b.band hl (S b.band b.data hk hs) (L hl hd (V hl hd hq))
  have he : SidTarget p q := by
    rcases hspec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact J
    · exact B
    exact T0
  obtain ⟨η,e⟩ := arc_root_ex (show 0 < q by omega)
  obtain ⟨i,j,m,n,hi,hj,hm,hn',ho,hp⟩ := he η e
  exact hp.not_ge (P b.band b.data e hk (by omega : i < k) (by omega : j < k)
    (by omega : m < k) (by omega : n < k) ho)

theorem tight_small {p q : ℕ} {y a : ℕ → ℤ} (b : TightBoard p q y a)
    (hq : q ≤ 10^540) (hl : 0 < Sep.delta p q) : False :=
  tight_small_of sid_cube sid_square trio_finite sid_large sid_small
    sid_short sid_middle sid_long sid_pair b hq hl

theorem tight_escape_of (D : type_of% @tight_data) (L : type_of% @fourth_loop)
    (C : type_of% @arc_turn) (S : type_of% @tight_small) (H : type_of% @tight_huge)
    {x : ℕ} (hx : LeastBad x) : ∃ i, 769*x < 256*arcOdd x i := by
  classical
  by_contra! ht
  obtain ⟨p,_,hp,_,hret,_⟩ := L hx (tight_four ht)
  have e : ∃ t, 0 < t ∧ F t x = x := ⟨p,hp,hret⟩
  let p₀ := Nat.find e
  obtain ⟨hp₀,he⟩ : 0 < p₀ ∧ F p₀ x = x := Nat.find_spec e
  have hm (t : ℕ) (ht : 0 < t) (hl : t < p₀) : F t x ≠ x :=
    fun hh => Nat.find_min e hl ⟨ht,hh⟩
  have l : ArcLoop x p₀ (odds p₀ x) := ⟨hx.1,hp₀,he,rfl,arc_simple he hm⟩
  obtain ⟨_,_,_,hl,_⟩ := C l.bad l.pos l.back l.count
  obtain ⟨y,a,b⟩ := D hx ht l
  exact (le_or_gt (odds p₀ x) (10^540)).elim (fun h => S b h hl) (fun h => H b h hl)

theorem tight_escape {x : ℕ} (hx : LeastBad x) : ∃ i, 769*x < 256*arcOdd x i :=
  tight_escape_of tight_data fourth_loop arc_turn tight_small tight_huge hx

end Coverage.CoprimeAttack.Fourth
