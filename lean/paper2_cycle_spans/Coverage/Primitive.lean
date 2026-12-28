import Coverage.Form
namespace Coverage.Sep
open Nat Finset
noncomputable section

def Node (x : ℝ) := x=2 ∨ x=3 ∨ x=4
def Cleared (L : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (L:ℝ)*x = z

theorem Cleared.add {L : ℕ} {x y : ℝ} (hx : Cleared L x) (hy : Cleared L y) :
    Cleared L (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [mul_add,ha,hb,Int.cast_add]⟩

theorem Cleared.sub {L : ℕ} {x y : ℝ} (hx : Cleared L x) (hy : Cleared L y) :
    Cleared L (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,by rw [mul_sub,ha,hb,Int.cast_sub]⟩

theorem Cleared.smul {L : ℕ} {x : ℝ} (hx : Cleared L x) (a : ℤ) :
    Cleared L ((a:ℝ)*x) := by
  obtain ⟨b,hb⟩ := hx
  exact ⟨a*b,by rw [mul_left_comm,hb,Int.cast_mul]⟩

theorem large_of_cleared {L : ℕ} {x : ℝ} (hl : 0 < L) (h : Cleared L x) (hx : 0 < x) :
    1 ≤ (L:ℝ)*x := by
  obtain ⟨a,ha⟩ := h
  have h1 : 0 < (a:ℝ) := ha ▸ (by positivity : 0 < (L:ℝ)*x)
  have h2 : (0:ℤ) < a := by exact_mod_cast h1
  rw [ha];exact_mod_cast (show 1 ≤ a by omega)

theorem int_mon (c u v : ℕ) {x : ℝ} (hx : Node x) : ∃ z : ℤ, mon c u v x = z := by
  have h : ∃ a b : ℤ, -x = a ∧ -12/x = b := by
    rcases hx with rfl|rfl|rfl
    · exact ⟨-2,-6,by norm_num,by norm_num⟩
    · exact ⟨-3,-4,by norm_num,by norm_num⟩
    · exact ⟨-4,-3,by norm_num,by norm_num⟩
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨c*a^u*b^v,by unfold mon; rw [ha,hb];push_cast;rfl⟩

theorem divides_shift {u v d : ℕ} (hu : u ≤ d) (hv : v ≤ d) (h : u ≠ v) :
    ∃ z : ℤ, (lcmUpto d:ℝ) = z*((u:ℝ)-v) := by
  have aux (a b : ℕ) (hab : b < a) (ha : a ≤ d) :
      ∃ k : ℕ, (lcmUpto d:ℝ) = (k:ℝ)*((a:ℝ)-b) := by
    have hd : a-b ∣ lcmUpto d :=
      dvd_lcm (f:=id) (s:=Icc 1 d) (show a-b ∈ Icc 1 d from mem_Icc.mpr ⟨by omega,by omega⟩)
    obtain ⟨k,hk⟩ := hd
    refine ⟨k,?_⟩
    rw [hk,Nat.cast_mul,Nat.cast_sub hab.le,mul_comm]
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨k,hk⟩ := aux _ _ h hv
    exact ⟨-(k:ℤ),by rw [hk];push_cast; ring⟩
  · obtain ⟨k,hk⟩ := aux _ _ h hu
    exact ⟨k,by push_cast;exact hk⟩

def IsPrim (L : ℕ) (f : ℝ → ℝ) (G : ℝ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ C ≤ f (-1) ∧
  (∀ x, 0 < x → HasDerivAt G (f x / x) x) ∧
  ∀ x, Node x → Cleared L (G x - C*Real.log x)

theorem mon_prim {d : ℕ} (c u v : ℕ) (hu : u ≤ d) (hv : v ≤ d) :
    ∃ G C, IsPrim (lcmUpto d) (mon c u v) G C := by
  by_cases h : u=v
  · subst v
    have he (x : ℝ) (hx : x ≠ 0) : mon c u u x = (c:ℝ)*12^u := by
      rw [mon,mul_assoc,←mul_pow,show -x*(-12/x)=12 by field_simp]
    let C := (c:ℝ)*12^u
    refine ⟨fun x => C*Real.log x,C,by unfold C;positivity,
      (he _ (by norm_num)).ge,?_,fun _ _ => ⟨0,by simp⟩⟩
    intro x hx
    rw [he _ hx.ne',div_eq_mul_inv]
    exact (Real.hasDerivAt_log hx.ne').const_mul C
  let r := (u:ℝ)-v
  have hr : r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  refine ⟨fun x => mon c u v x / r,0,le_rfl,by simp [mon],?_,?_⟩
  · intro x hx
    convert ((mon_euler c u v) x hx).div_const r using 1
    change mon c u v x / x = r * mon c u v x / x / r
    field_simp
  · intro x hx
    obtain ⟨z,hz⟩ := divides_shift hu hv h
    obtain ⟨w,hw⟩ := int_mon c u v hx
    change (lcmUpto d:ℝ) = z*r at hz
    refine ⟨z*w,?_⟩
    dsimp only; rw [zero_mul,sub_zero,hw,hz,Int.cast_mul];field_simp

theorem primitive {d : ℕ} {f : ℝ → ℝ} (hf : Form d f) :
    ∃ G C, IsPrim (lcmUpto d) f G C := by
  induction hf with
  | term c u v hu hv => exact mon_prim c u v hu hv
  | @plus f g _ _ ih ig =>
    obtain ⟨F,C,hC,bC,hF,tF⟩ := ih
    obtain ⟨G,D,hD,bD,hG,tG⟩ := ig
    refine ⟨fun x => F x + G x,C+D,add_nonneg hC hD,add_le_add bC bD,?_,?_⟩
    · intro x hx
      rw [add_div]
      exact (hF _ hx).add (hG _ hx)
    · intro x hx
      rw [add_mul,add_sub_add_comm]
      exact (tF _ hx).add (tG _ hx)
end
end Coverage.Sep
