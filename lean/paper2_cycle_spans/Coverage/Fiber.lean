import Coverage.Gate
import Coverage.Shift
import Coverage.Drift
import Coverage.Law
-- T289 (audit copy): import block pruned; removed: 
namespace Coverage
open Collatz InverseBudget Finset

def Probe (x t j n q : ℕ) : Prop :=
  q < 3^n ∧ Gate j n x (x+2^t*q)

theorem lift_inj {x t n a b : ℕ} (ha : a < 3^n) (hb : b < 3^n)
    (h : x+2^t*a ≡ x+2^t*b [MOD 3^n]) : a = b := by
  have he : a % 3^n = b % 3^n := Nat.ModEq.cancel_left_of_coprime (c:=2^t)
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)) (Nat.ModEq.add_left_cancel' x h)
  rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at he

theorem fiber_upper_of (G0 : type_of% @gate_bound) :
    ∀ {x t j n : ℕ} {S : Finset ℕ}, (∀ q ∈ S, Probe x t j n q) →
    (x+2)^2 * S.card ≤ 36 * 3^n := by
  intro x t j n S hs
  let g := fun q : ℕ => x+2^t*q
  have hi : Set.InjOn g S := fun a ha b hb h =>
    lift_inj (hs a ha).1 (hs b hb).1 (congrArg (· % (3^n)) h)
  have hz : Separate n (S.image g) := by
    intro u hu v hv he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact congrArg g (lift_inj (hs a ha).1 (hs b hb).1 he)
  have hg : ∀ z ∈ S.image g, Gate j n x z := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    exact (hs q hq).2
  have hc := G0 (by positivity) hz hg
  rw [card_image_of_injOn hi] at hc
  exact_mod_cast hc

theorem fiber_upper {x t j n : ℕ} {S : Finset ℕ} (hs : ∀ q ∈ S, Probe x t j n q) :
    (x+2)^2 * S.card ≤ 36 * 3^n := fiber_upper_of gate_bound hs

theorem gain_gate {j n z : ℕ} {a : ℚ} {w : Word}
    (hz : 0 < z) (hj : w.length ≤ j) (hn : odd w ≤ n)
    (hl : Legal w z) (ha : a < 4 * gain w) : Gate j n a z := by
  obtain ⟨u,hu,he,hy,ho⟩ := realize hz hl
  refine ⟨u,w.length,hj,ho.trans_le hn,hy,?_⟩
  rw [ho]
  have hrat : (2:ℚ)^w.length*z = (3:ℚ)^odd w*u + num w := by exact_mod_cast he
  have hn0 : 0 ≤ (num w:ℚ) := by positivity
  rw [gain,G,← mul_div_assoc,lt_div_iff₀ (by positivity)] at ha
  linarith

theorem probe_cover {x : ℕ} (hx : 0 < x) (t j n : ℕ) (B : ℚ) (hb : x ≤ 4 * B) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Probe x t j n q) ∧ (covered B j n).card ≤ S.card := by
  classical
  let S := (range (3^n)).filter (Probe x t j n)
  let g := fun q : ℕ => (x+2^t*q) % 3^n
  have hi : Set.InjOn g (range (3^n)) := by
    intro a ha b hb' h
    exact lift_inj (mem_range.mp ha) (mem_range.mp hb') h
  have hp : (range (3^n)).image g = range (3^n) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨q,_,rfl⟩ := mem_image.mp hu
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    · rw [card_image_of_injOn hi]
  refine ⟨S,fun q hq => (mem_filter.mp hq).2,le_trans (b:=(S.image g).card) ?_ card_image_le⟩
  apply card_le_card (t:=S.image g)
  intro u hu
  obtain ⟨w,hw,hwc⟩ := mem_biUnion.mp hu
  have hr := (mem_filter.mp hwc).1
  rw [← hp] at hr
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
  refine mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,mem_range.mp hq,?_⟩,rfl⟩
  have hodd := leaf_budget hw
  apply gain_gate (w:=w) (by positivity) (by simpa using (leaf_info hw).2.2.2) hodd
  · apply legal_congr (mem_filter.mp hwc).2
    have he : g q ≡ x+2^t*q [MOD 3^n] := by simp [g,Nat.ModEq]
    exact he.of_dvd (pow_dvd_pow 3 hodd)
  · exact hb.trans_lt (mul_lt_mul_of_pos_left (leaf_info hw).2.1 (by norm_num))

theorem dyadic {x : ℕ} (hx : 5 ≤ x) :
    ∃ s : ℕ, 0 < s ∧ x ≤ 4*2^s ∧ 2*2^s < x := by
  have he : ∃ s : ℕ, x ≤ 4 * 2^s := ⟨x,by have := Nat.lt_two_pow_self (n:=x); omega⟩
  have h := Nat.find_spec he
  have hmin := fun m (hm : m < Nat.find he) => Nat.find_min he hm
  generalize Nat.find he = s at h hmin
  cases s with
  | zero => norm_num at h; omega
  | succ s =>
    have h' := hmin s (Nat.lt_succ_self _)
    exact ⟨s+1,by omega,h,by rw [pow_succ]; omega⟩

theorem fiber_lower_of (L : type_of% @law) (D : type_of% @drift) :
    ∀ {x : ℕ}, 5 ≤ x → ∃ s : ℕ, 0 < s ∧ x ≤ 4*2^s ∧ 2*2^s < x ∧
      ∀ t : ℕ, ∃ S : Finset ℕ, (∀ q ∈ S, Probe x t (18*s) (12*s) q) ∧
        3^(12*s) ≤ 33*x^2*S.card := by
  intro x hx
  obtain ⟨s,hs,h1,h2⟩ := dyadic hx
  refine ⟨s,hs,h1,h2,?_⟩
  intro t
  obtain ⟨S,hS,hc⟩ := probe_cover (x:=x) (by omega) t (18*s) (12*s) ((2:ℚ)^s) (by exact_mod_cast h1)
  refine ⟨S,hS,?_⟩
  have hp := (mul_le_mul_of_nonneg_right (D hs)
    (by positivity : 0 ≤ (3:ℚ)^(12*s))).trans
    (L (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=s)) (18*s) (12*s)).2
  have hc' : ((covered ((2:ℚ)^s) (18*s) (12*s)).card:ℚ) ≤ S.card := by exact_mod_cast hc
  have hx' : (2:ℚ)*2^s ≤ x := by exact_mod_cast h2.le
  have hu : (3:ℚ)^(12*s) ≤ 33*(x:ℚ)^2*S.card := by
    calc
      _ ≤ 33 * ((2:ℚ)*2^s)^2 * (covered ((2:ℚ)^s) (18*s) (12*s)).card := by linarith
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hx' 2) (by norm_num)) hc' (by positivity) (by positivity)
  exact_mod_cast hu

theorem fiber_lower {x : ℕ} (hx : 5 ≤ x) :
    ∃ s : ℕ, 0 < s ∧ x ≤ 4*2^s ∧ 2*2^s < x ∧
      ∀ t : ℕ, ∃ S : Finset ℕ, (∀ q ∈ S, Probe x t (18*s) (12*s) q) ∧
        3^(12*s) ≤ 33*x^2*S.card :=
  fiber_lower_of law drift hx

theorem fiber {x : ℕ} (hx : 5 ≤ x) :
    ∃ s : ℕ, 0 < s ∧ x ≤ 4*2^s ∧ 2*2^s < x ∧
      ∀ t : ℕ, ∃ S : Finset ℕ, (∀ q ∈ S, Probe x t (18*s) (12*s) q) ∧
        3^(12*s) ≤ 33*x^2*S.card ∧
        ∀ j n (U : Finset ℕ), (∀ q ∈ U, Probe x t j n q) → (x+2)^2 * U.card ≤ 36 * 3^n := by
  obtain ⟨s,hs,h1,h2,h⟩ := fiber_lower hx
  refine ⟨s,hs,h1,h2,?_⟩
  intro t
  obtain ⟨S,hS,hc⟩ := h t
  exact ⟨S,hS,hc,fun _ _ _ hu => fiber_upper hu⟩
end Coverage
