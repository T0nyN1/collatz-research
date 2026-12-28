import FirstMerge.Count
import Comparator
-- T289 (audit copy): import block pruned; removed: 
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 512
namespace FirstMerge
open Collatz InverseOpt InverseBudget Finset

/-- Ratio of the multiplicative gain of the alternative route and that
    of the primary prefix. The endpoints agree exactly. -/
def score (x i a e : ℕ) : ℚ :=
  ((2:ℚ)^(i+1)*3^(odds (e+1) a)) / (3^(odds (i+1) x)*2^(e+1))

def scale (x : ℕ) := (2:ℚ)^331*x

variable {x i e a : ℕ} {I : Finset ℕ} {A E : ℕ → ℕ}

theorem posF (p : 0<x) (t : ℕ) : 0<F t x := by
  induction t with
  | zero => exact p
  | succ t ih => unfold F at *; rw [orbit_succ']; exact posT ih

theorem expansionT (p : 0<x) (n : ℕ) :
    (2:ℚ)^n * F n x ≤ 3^odds n x*x*(∏ i ∈ range n, factor (F i x)) := by
  induction n with
  | zero => simp [F,odds]
  | succ n ih =>
    have one (u : ℕ) (hu : 0<u) :
        2*(T u:ℚ)≤(3:ℚ)^(u%2)*u*factor u := by
      by_cases e : u%2=0
      · have h : 2*T u=u := by unfold T; split <;> omega
        have c : (2:ℚ)*T u=u := by exact_mod_cast h
        rw [c,e,pow_zero,one_mul]
        exact le_mul_of_one_le_right (by positivity) (fac_ge u)
      · have h : 2*T u=3*u+1 := by unfold T; split <;> omega
        have c : (2:ℚ)*T u=3*u+1 := by exact_mod_cast h
        rw [c,show u%2=1 by omega,pow_one]
        unfold factor cost
        have nz : (u:ℚ)≠0 := by positivity
        apply le_of_eq
        field_simp
    have v := one (F n x) (posF p _)
    have d := fac_ge (F n x)
    have nd : 0≤factor (F n x) := by linarith
    rw [odds,pow_add (3:ℚ),prod_range_succ,pow_succ (2:ℚ)]
    have link : F (n+1) x=T (F n x) := orbit_succ' _ _ _
    rw [link]
    change _ ≤ 3^odds n x * 3^(F n x%2) * (x:ℚ) * _
    calc
      _ = 2^n*(2*(T (F n x):ℚ)) := by ring
      _ ≤ 2^n*(3^(F n x%2)*(F n x:ℚ)*factor (F n x)) :=
        mul_le_mul_of_nonneg_left v (by positivity)
      _ = (2^n*(F n x:ℚ))*(3^(F n x%2)*factor (F n x)) := by ring
      _ ≤ (3^odds n x*x*(∏ i ∈ range n, factor (F i x)))*
          (3^(F n x%2)*factor (F n x)) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by ring

theorem driftT (p : 0<x) (inj : Fresh x) (n : ℕ) :
    (2:ℚ)^n*F n x ≤ 3^odds n x*scale x := by
  let S := (range n).image (fun i => F i x)
  have free : Free S := by
    intro r a ha b hb e
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    change F r (F i x)=F r (F j x) at e
    rw [←addF,←addF] at e
    have := inj e
    exact congrArg (fun k => F k x) (Nat.add_right_cancel this)
  have pack (j : ℕ) : (S.filter (fun y => y<32^j)).card ≤ 29^j+2*27^j+5*j :=
    (packing _ j (free.sub (filter_subset _ _)) (fun _ h => (mem_filter.mp h).2)).trans
      (Nat.le_add_right _ _)
  have l : ∀ y ∈ S, 1≤y := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact posF p i
  have u := product_bound 1 (by decide) S pack l
  unfold S at u
  rw [prod_image (inj.injOn (s:=↑(range n))),show max 1 bound=2^330 by decide] at u
  push_cast at u
  have b : (∏ i ∈ range n, factor (F i x))≤(2:ℚ)^331 := by
    rw [pow_succ]; linarith only [u]
  apply (expansionT p n).trans
  unfold scale
  exact (mul_le_mul_of_nonneg_left b (show (0:ℚ)≤3^odds n x*x by positivity)).trans
    (le_of_eq (by ring))

theorem Branch.estimate (h : Branch x i a e) (inj : Fresh x) (p : 0<x) :
    score x i a e ≤ scale x*cost a := by
  have pos := h.positive p
  have g := base_growth (e+1) a
  rw [h.arrival] at g
  have v : (3:ℚ)^odds (e+1) a*a≤2^(e+1)*F (i+1) x := by exact_mod_cast g
  have d := driftT p inj (i+1)
  unfold score cost
  rw [←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = 2^(i+1)*((3:ℚ)^odds (e+1) a*a) := by ring
    _ ≤ 2^(i+1)*(2^(e+1)*(F (i+1) x:ℚ)) := mul_le_mul_of_nonneg_left v (by positivity)
    _ = 2^(e+1)*(2^(i+1)*(F (i+1) x:ℚ)) := by ring
    _ ≤ 2^(e+1)*(3^odds (i+1) x*scale x) := mul_le_mul_of_nonneg_left d (by positivity)
    _ = _ := by ring

theorem Family.total (h : Family x I A E) (inj : Fresh x) (p : 0<x) :
    ∑ i ∈ I, score x i (A i) (E i) ≤ scale x*210240 := by
  calc
    _ ≤ ∑ i ∈ I, scale x*cost (A i) := sum_le_sum (fun i hi => (h i hi).estimate inj p)
    _ = scale x*∑ i ∈ I, cost (A i) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.budget inj p) (by unfold scale; positivity)

#print axioms driftT
#print axioms Branch.estimate
#print axioms Family.total
end FirstMerge
