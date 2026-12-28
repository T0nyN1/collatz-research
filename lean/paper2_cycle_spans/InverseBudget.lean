import Collatz.Basic.Defs

namespace InverseBudget
open Collatz

/-- At most one representative of each residue class. -/
def Separate (N : ℕ) (Y : Finset ℕ) :=
  ∀ y ∈ Y, ∀ z ∈ Y, y ≡ z [MOD 3^N] → y = z

theorem Separate.sub {N : ℕ} {Y Z : Finset ℕ} (hs : Separate N Y)
    (h : Z ⊆ Y) : Separate N Z :=
  fun y hy z hz => hs y (h hy) z (h hz)

/-- A reverse branch with k odd steps occupies one class at precision k. -/
theorem oneClass {Y : Finset ℕ} {N k a c : ℕ} (hk : k ≤ N) (hY : Separate N Y)
    (h : ∀ y ∈ Y, ∃ x : ℕ, 2^a*y = 3^k*x+c) :
    3^k * Y.card ≤ 3^N := by
  let f := fun y : ℕ => (y / 3^k) % 3^(N-k)
  have hcard : Y.card ≤ 3^(N-k) := by
    rw [← Finset.card_range (3^(N-k))]
    apply Finset.card_le_card_of_injOn f
    · intro y _
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity : 0 < (3:ℕ)^(N-k)))
    · intro y hy z hz heq
      obtain ⟨x,hx⟩ := h y hy
      obtain ⟨w,hw⟩ := h z hz
      have hm : y ≡ z [MOD 3^k] := by
        apply Nat.ModEq.cancel_left_of_coprime (c := 2^a)
          (Nat.Coprime.pow k a (by decide : Nat.Coprime 3 2))
        rw [hx,hw]
        exact (show 3^k*x ≡ 3^k*w [MOD 3^k] from by simp [Nat.ModEq]).add_right c
      have hd : y / 3^k ≡ z / 3^k [MOD 3^(N-k)] := heq
      have hmul := hd.mul_left' (3^k)
      rw [← pow_add, Nat.add_sub_of_le hk] at hmul
      have hsum := hmul.add_left (y % 3^k)
      rw [Nat.mod_add_div, (show y % 3^k = z % 3^k from hm), Nat.mod_add_div] at hsum
      exact hY y hy z hz hsum
  calc
    _ ≤ 3^k * 3^(N-k) := Nat.mul_le_mul_left _ hcard
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk]

/-- Odd steps on the half-open time interval [0,t). -/
def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => odds t x + orbit T t x % 2

/-- A reverse node after a short steps, k of them odd, with offset c.
    The current endpoint is at least r. -/
def Node (N m fuel k a c r y : ℕ) : Prop :=
  ∃ x t : ℕ, x < m ∧ t ≤ fuel ∧ 2^a*y = 3^k * orbit T t x + c ∧ r ≤ orbit T t x ∧ k + odds t x ≤ N

theorem branch {N m f k a c y r : ℕ} (hr : m ≤ r) (h : Node N m (f+1) k a c r y) :
    Node N m f k (a+1) (2*c) (2*r) y ∨
    Node N m f (k+1) (a+1) (3^k+2*c) ((2*r+1)/3) y := by
  obtain ⟨x,t,hx,ht,he,hb,hk⟩ := h
  cases t with
  | zero => simp at hb; omega
  | succ t =>
    rw [orbit_succ'] at he hb
    rw [odds] at hk
    set w := orbit T t x
    set z := T w
    have hT : z = T w := rfl
    unfold T at hT
    split at hT
    · have heq : w = 2*z := by omega
      left
      refine ⟨x,t,hx,by omega,?_,show 2*r ≤ w by omega,by omega⟩
      change 2^(a+1)*y = 3^k*w+2*c
      rw [pow_succ', mul_assoc, he, heq]
      ring
    · have heq : 2*z = 3*w+1 := by omega
      right
      refine ⟨x,t,hx,by omega,?_,show (2*r+1)/3 ≤ w by omega,by omega⟩
      change 2^(a+1)*y = 3^(k+1)*w+(3^k+2*c)
      rw [pow_succ', mul_assoc, he, mul_add, mul_left_comm 2 (3^k), heq, pow_succ]
      ring

/-- Cleared denominators for the supersolution 1/(r+2)^2. -/
theorem potential {r : ℕ} (hr : 4 ≤ r) :
    (r+2)^2*((2*r+5)^2+3*(2*r+2)^2) ≤ (2*r+2)^2*(2*r+5)^2 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hr
  let r := 4 + u
  have he : (2*r+2)^2*(2*r+5)^2 =
      (r+2)^2*((2*r+5)^2+3*(2*r+2)^2) + (4*u^3 + 47*u^2 + 140*u + 16) := by
    dsimp [r]
    ring
  exact he.symm ▸ Nat.le_add_right _ _

theorem combine {r A B C : ℕ} (hr : 4 ≤ r)
    (he : (2*r+2)^2*A ≤ C) (ho : (2*r+5)^2*B ≤ 3*C) :
    (r+2)^2*(A+B) ≤ C := by
  let p := (2*r+2)^2
  let q := (2*r+5)^2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p*q by dsimp [p,q]; positivity)
  calc
    _ = (r+2)^2*(q*(p*A)+p*(q*B)) := by ring
    _ ≤ (r+2)^2*(q*C+p*(3*C)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ he) (Nat.mul_le_mul_left _ ho))
    _ = (r+2)^2*(q+3*p)*C := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (potential hr)

theorem budget {N m : ℕ} (hm : 4 ≤ m)
    (fuel k a c r : ℕ) (Y : Finset ℕ)
    (hY : Separate N Y)
    (h : ∀ y ∈ Y, Node N m fuel k a c r y) :
    (r+2)^2 * (3^k * Y.card) ≤ (m+1)^2 * 3^N := by
  classical
  induction fuel generalizing k a c r Y with
  | _ =>
    by_cases hy : Y.Nonempty
    case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hy]
    have hk : k ≤ N := by
      obtain ⟨z,hz⟩ := hy
      obtain ⟨_,_,_,_,_,_,hk⟩ := h z hz
      omega
    by_cases ht : r < m
    · have hc : 3^k * Y.card ≤ 3^N := by
        apply oneClass (k:=k) (a:=a) (c:=c) (by omega) hY
        intro y hy
        obtain ⟨x,t,_,_,he,_⟩ := h y hy
        exact ⟨_,he⟩
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hc
    · push Not at ht
      first
      | have hempty : Y = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro y hy
          obtain ⟨x,t,hx,ht',_,hb,_⟩ := h y hy
          have heq : t = 0 := by omega
          rw [heq,orbit_zero] at hb
          omega
        simp [hempty]
      | rename_i f ih
        let E := Y.filter (Node N m f k (a+1) (2*c) (2*r))
        let O := Y.filter (Node N m f (k+1) (a+1) (3^k+2*c) ((2*r+1)/3))
        have hE := ih k (a+1) (2*c) (2*r) E
          (hY.sub (Finset.filter_subset _ _)) (fun _ hy => (Finset.mem_filter.mp hy).2)
        have hO := ih (k+1) (a+1) (3^k+2*c) ((2*r+1)/3) O
          (hY.sub (Finset.filter_subset _ _)) (fun _ hy => (Finset.mem_filter.mp hy).2)
        have hcov : Y ⊆ E ∪ O := by
          intro y hy
          apply Finset.mem_union.mpr
          rcases branch ht (h y hy) with hh | hh
          · exact Or.inl (Finset.mem_filter.mpr ⟨hy,hh⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hy,hh⟩)
        have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have ho : (2*r+5)^2 * (3^k * O.card) ≤ 3 * ((m+1)^2 * 3^N) := calc
          _ ≤ (3*((2*r+1)/3+2))^2 * (3^k * O.card) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
          _ = 3 * (((2*r+1)/3+2)^2 * (3^(k+1) * O.card)) := by rw [pow_succ]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ hO
        apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))
        rw [mul_add]
        exact combine (hm.trans ht) hE ho

/-- The witnesses can have any finite total duration, independently for each target. -/
theorem finiteWitnesses {N m H : ℕ} (Y : Finset ℕ)
    (h : ∀ y ∈ Y, H ≤ y ∧ ∃ x t : ℕ, x < m ∧ odds t x ≤ N ∧ orbit T t x = y) :
    ∃ f, ∀ y ∈ Y, Node N m f 0 0 0 H y := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert y Y hy ih =>
    obtain ⟨f,hf⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    obtain ⟨he,x,t,hx,ht,hxy⟩ := h y (Finset.mem_insert_self _ _)
    refine ⟨max t f, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨x,t,hx,le_max_left _ _,by simp [hxy],by simpa [hxy] using he,by simpa using ht⟩
    · obtain ⟨u,v,hu,hv,hs⟩ := hf z hz
      exact ⟨u,v,hu,hv.trans (le_max_right _ _),hs⟩

/-- Upper bound on distinct residues reached from below m with at most N odd steps. -/
theorem coverage {N m H : ℕ} (hm : 4 ≤ m)
    {Y : Finset ℕ} (hY : Separate N Y)
    (h : ∀ y ∈ Y, H ≤ y ∧ ∃ x t : ℕ, x < m ∧ odds t x ≤ N ∧ orbit T t x = y) :
    (H+2)^2 * Y.card ≤ (m+1)^2 * 3^N := by
  obtain ⟨f,hf⟩ := finiteWitnesses Y h
  simpa using budget hm f 0 0 0 H Y hY hf

theorem twoBand {N m : ℕ} (hm : 4 ≤ m)
    {Y : Finset ℕ} (hY : Separate N Y)
    (h : ∀ y ∈ Y, 2*m ≤ y ∧ ∃ x t : ℕ, x < m ∧ odds t x ≤ N ∧ orbit T t x = y) :
    4 * Y.card ≤ 3^N := by
  have hb := coverage hm hY h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (m+1)^2 by positivity)
  calc
    _ = (2*m+2)^2*Y.card := by ring
    _ ≤ _ := hb

/-- A cubic exponent with the same shifts already fails at a singleton. -/
theorem cubicFails :
    Separate 1 {44} ∧
    (∀ y ∈ ({44} : Finset ℕ), 44 ≤ y ∧
      ∃ x t : ℕ, x < 30 ∧ odds t x ≤ 1 ∧ orbit T t x = y) ∧
    (30+1)^3 * 3^1 < (44+2)^3 * ({44} : Finset ℕ).card := by
  refine ⟨by simp [Separate], ?_, by norm_num⟩
  intro y hy
  simp only [Finset.mem_singleton] at hy
  subst y
  exact ⟨le_rfl,29,1,by decide,by decide,rfl⟩

/-- At precision N+2 and sufficiently large m, the word 11 alone realizes
    a full ninth of all classes above height 2*m. -/
theorem ninth {N m : ℕ} (hm : 36*3^N ≤ m) :
    ∃ Y : Finset ℕ, Separate (N+2) Y ∧ Y.card = 3^N ∧
      ∀ y ∈ Y, 2*m ≤ y ∧ ∃ x t : ℕ, x < m ∧ odds t x ≤ N+2 ∧ orbit T t x = y := by
  let f := fun i : ℕ => 9*(m/4-i)-1
  refine ⟨(Finset.range (3^N)).image f,?_,?_,?_⟩
  · intro y hy z hz hmod
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hi hj
    rcases le_total (f i) (f j) with hl | hl
    · have he := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hl).mp hmod)
        (by rw [pow_add]; dsimp [f]; omega)
      omega
    · have he := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hl).mp hmod.symm)
        (by rw [pow_add]; dsimp [f]; omega)
      omega
  · rw [Finset.card_image_iff.mpr, Finset.card_range]
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    dsimp [f] at heq
    omega
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hi
    let q := m/4-i
    have hq : 0 < q := by dsimp [q]; omega
    have h1 : T (4*q-1) = 6*q-1 := by unfold T; split <;> omega
    have h2 : T (6*q-1) = 9*q-1 := by unfold T; split <;> omega
    change 2*m ≤ 9*q-1 ∧ _
    refine ⟨by dsimp [q]; omega,4*q-1,2,by dsimp [q]; omega,?_,?_⟩
    · simp only [odds, orbit_zero, orbit_succ, h1]
      omega
    · simp only [orbit_succ, orbit_zero, h1, h2]
      rfl

#print axioms ninth
#print axioms cubicFails
#print axioms oneClass
#print axioms branch
#print axioms potential
#print axioms coverage
#print axioms twoBand
end InverseBudget
