import Coverage.EndFull
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

open scoped Classical

def lands (a n : ℕ) : Prop := 0<n ∧ ∃ t, orbit collatz t n=a

def BackDensity : Prop :=
  ∀ a : ℕ, 0<a → ¬3∣a → ∃ c : ℝ, 0<c ∧ ∃ K : ℕ, ∀ N : ℕ, K≤N →
    c*N ≤ (((range N).filter (lands a)).card:ℝ)

theorem Preserved.basic (hp : Preserved f) (n : ℕ) : f (collatz n)=f n := by
  by_cases h : n%2=0
  · rw [show collatz n=T n by simp [collatz,T,h],hp]
  rw [show collatz n=2*T n by unfold collatz T;split_ifs;omega,
    hp.steady.1 _ (by unfold T;split <;> omega),hp]

theorem Preserved.value (hp : Preserved f) {a n : ℕ} (h : lands a n) : f n=f a := by
  obtain ⟨_,t,rfl⟩ := h
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_succ',hp.basic,←ih]

theorem Preserved.unit (hp : Preserved f) {n : ℕ} (hn : 0<n) :
    ∃ a, 0<a ∧ ¬3∣a ∧ f n=f a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n%2=0
    · have hv : T n=n/2 := by simp [T,h]
      obtain ⟨a,ha,hf,he⟩ := ih (T n) (by omega) (by omega)
      exact ⟨a,ha,hf,(hp n).symm.trans he⟩
    have hv : T n=(3*n+1)/2 := by simp [T,h]
    exact ⟨T n,by omega,by omega,(hp n).symm⟩

theorem pin_bound (hp : Preserved f) (a N : ℕ) :
    (((range N).filter (lands a)).card:ℝ)*|f a| ≤ runSum (fun n => |f n|) N := by
  let p := (range N).filter (lands a)
  calc
    _ = ∑ _n ∈ p, |f a| := by simp [sum_const,nsmul_eq_mul,p]
    _ = ∑ n ∈ p, |f n| := sum_congr rfl fun n hn =>
      congrArg abs (hp.value (mem_filter.mp hn).2).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => abs_nonneg _)

theorem end_pin (D : BackDensity) (hp : Preserved f)
    (ht : Tendsto (fullMean f) atTop (𝓝 0)) (n : ℕ) (hn : 0<n) : f n=0 := by
  obtain ⟨a,ha,hf,he⟩ := hp.unit hn
  rw [he]
  by_contra h
  obtain ⟨c,hc,K,hK⟩ := D a ha hf
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (ht.eventually_lt_const (mul_pos hc (abs_pos.mpr h)))
  let N := K+L+1
  have hh := (div_lt_iff₀ (show (0:ℝ)<N by exact_mod_cast (show 0<N by unfold N;omega))).mp
    (hL N (by unfold N;omega))
  have hu := (mul_le_mul_of_nonneg_right (hK N (by unfold N;omega))
    (abs_nonneg (f a))).trans (pin_bound hp a N)
  exact hh.not_ge (le_trans (le_of_eq (by ring)) hu)

end
end Coverage.Shade
