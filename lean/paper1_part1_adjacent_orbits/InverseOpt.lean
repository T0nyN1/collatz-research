import InverseBarrier
import InverseBudget
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace InverseOpt
open Collatz InverseBarrier InverseBudget

abbrev F (n x : ℕ) := orbit T n x

def wt : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, x => wt n x * (2 + F n x % 2)

theorem shift (n x a : ℕ) :
    F n (x+2^n*a) = F n x + 3^(odds n x)*a ∧ wt n (x+2^n*a) = wt n x := by
  induction n generalizing a with
  | zero => simp [F,odds,wt]
  | succ n ih =>
    obtain ⟨h,e⟩ := ih (2*a)
    rw [pow_succ 2, mul_assoc]
    have he : F n (x+2^n*(2*a)) = F n x + 2*(3^(odds n x)*a) := by rw [h]; ring
    have ho : F n (x+2^n*(2*a))%2 = F n x%2 := by omega
    constructor
    · change orbit T (n+1) _ = orbit T (n+1) _ + _
      rw [orbit_succ',orbit_succ',odds,pow_add]
      change T (F n _) = T (F n x) + 3^odds n x * 3^(F n x%2)*a
      rw [he]
      rcases (show F n x%2=0 ∨ F n x%2=1 by omega) with u|u <;>
        rw [u] <;> norm_num [T,u] <;> (try rw [mul_right_comm (3^odds n x) 3 a]) <;> omega
    · rw [wt,wt,e,ho]

theorem total (n : ℕ) : ∑ x ∈ Finset.range (2^n), wt n x = 5^n := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [pow_succ 2, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
    have eq (x : ℕ) : wt (n+1) x + wt (n+1) (2^n+x) = wt n x * 5 := by
      obtain ⟨a,b⟩ := shift n x 1
      simp only [mul_one] at a b
      have h := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=odds n x))
      rw [add_comm (2^n),wt,wt,b,a,← mul_add]
      congr 1
      omega
    simp_rw [eq]
    rw [← Finset.sum_mul,ih,pow_succ]

theorem weight_eq (n x : ℕ) :
    wt n x * 2^(odds n x) = 2^n * 3^(odds n x) := by
  induction n with
  | zero => simp [wt,odds]
  | succ n ih =>
    rw [wt,odds,pow_add 2 (odds n x),pow_add 3 (odds n x),pow_succ 2 n]
    change wt n x * (2+F n x%2)*(2^odds n x*2^(F n x%2)) =
      2^n*2*(3^odds n x*3^(F n x%2))
    rcases (show F n x%2=0 ∨ F n x%2=1 by omega) with h|h <;>
      rw [h] <;> nlinarith only [ih]

theorem heavy {n x : ℕ} (h : 3*n ≤ odds (5*n) x) : 108^n ≤ wt (5*n) x := by
  obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le h
  have p := weight_eq (5*n) x
  rw [e,pow_add,pow_add 3,pow_mul 2 3,pow_mul 2 5,pow_mul 3 3] at p
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8^n*2^b by positivity)
  calc
    108^n*(8^n*2^b) = 32^n*(27^n*2^b) := by
      rw [← mul_assoc,← mul_pow,← mul_assoc,← mul_pow]; norm_num
    _ ≤ 32^n*(27^n*3^b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide) _))
    _ = _ := p.symm

theorem growth (n x : ℕ) :
    2^n * F n x ≤ 3^odds n x * (x + 2^n) := by
  induction n with
  | zero => simp [F,odds]
  | succ n ih =>
    rw [pow_succ, mul_assoc,odds,pow_add]
    have eq : 2*F (n+1) x = 3^(F n x%2)*F n x + F n x%2 := by
      change 2*orbit T (n+1) x = _
      rw [orbit_succ']
      change 2*T (F n x) = _
      unfold T
      split
      · rename_i h; rw [h]; norm_num; omega
      · rw [show F n x%2=1 by omega]; norm_num; omega
    rw [eq]
    change 2^n * _ ≤ 3^odds n x * 3^(F n x%2) * _
    have a : 1 ≤ 3^odds n x := Nat.one_le_pow _ _ (by decide)
    rcases (show F n x%2=0 ∨ F n x%2=1 by omega) with h|h <;>
      rw [h] <;> nlinarith only [ih,Nat.mul_le_mul_right (2^n) a, Nat.zero_le (2^n)]

theorem light {n x : ℕ} (h : odds (5*n) x < 3*n) (hx : x < 32^n) :
    F (5*n) x < 2*27^n := by
  have g := growth (5*n) x
  rw [pow_mul 2] at g
  apply Nat.lt_of_mul_lt_mul_left (a:=32^n)
  refine lt_of_le_of_lt g ?_
  calc
    _ ≤ 3^(3*n)*(x+32^n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.le)
    _ < 3^(3*n)*(32^n+32^n) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by rw [pow_mul]; ring


def Free (S : Finset ℕ) : Prop := ∀ t, Set.InjOn (F t) ↑S

theorem Free.sub {S A : Finset ℕ} (h : Free S) (e : A ⊆ S) : Free A :=
  fun t _ hi _ hj => h t (e hi) (e hj)

theorem packing_at (S : Finset ℕ) (n : ℕ) (h : Set.InjOn (F (5*n)) ↑S) (hi : ∀ x ∈ S, x < 32^n) :
    S.card ≤ 29^n + 2*27^n := by
  let P := fun x => 3*n ≤ odds (5*n) x
  let A := S.filter P
  let B := S.filter (fun x => ¬P x)
  have ha : A.card ≤ 29^n := by
    have inc : A ⊆ Finset.range (2^(5*n)) := by
      intro x hx
      rw [Finset.mem_range, pow_mul]
      exact hi x (Finset.mem_filter.mp hx).1
    have h1 : A.card*108^n ≤ ∑ x ∈ A, wt (5*n) x := by
      simpa using Finset.sum_le_sum (s:=A)
        (f := fun _ => 108^n) (g:=wt (5*n)) (fun x hx => heavy (Finset.mem_filter.mp hx).2)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := wt (5*n)) inc
      (fun _ _ _ => Nat.zero_le _)
    rw [total] at h2
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 108^n by positivity)
    refine (h1.trans h2).trans ?_
    rw [← mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hb : B.card ≤ 2*27^n := by
    rw [← Finset.card_range (2*27^n)]
    apply Finset.card_le_card_of_injOn (F (5*n))
    · intro x hx
      obtain ⟨m,e⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_range.mpr (light (lt_of_not_ge e) (hi x m))
    · exact h.mono (Finset.filter_subset _ _)
  have hc : A.card+B.card=S.card := Finset.card_filter_add_card_filter_not P
  omega

theorem packing (S : Finset ℕ) (n : ℕ) (h : Free S) (hi : ∀ x ∈ S, x < 32^n) :
    S.card ≤ 29^n + 2*27^n := packing_at S n (h _) hi

#print axioms packing_at

def cost (x : ℕ) := (1:ℚ)/x
def q : ℚ := 29/32

theorem shell (S : Finset ℕ) (n : ℕ) (h : Free S)
    (lo : ∀ x ∈ S, 32^n ≤ x) (hi : ∀ x ∈ S, x < 32^(n+1)) :
    ∑ x ∈ S, cost x ≤ 83*q^n := by
  have b := packing S (n+1) h hi
  rw [pow_succ,pow_succ] at b
  have c : S.card ≤ 83*29^n := by
    have w := Nat.pow_le_pow_left (by decide : 27 ≤ 29) n
    omega
  calc
    ∑ x ∈ S, cost x ≤ ∑ _ ∈ S, (1:ℚ)/(32^n) :=
      Finset.sum_le_sum (fun x hx => one_div_le_one_div_of_le (by positivity)
        (show (32:ℚ)^n ≤ x by exact_mod_cast lo x hx))
    _ = (S.card:ℚ)*(1/32^n) := by simp
    _ ≤ ((83:ℚ)*29^n)*(1/32^n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
    _ = _ := by unfold q; rw [div_pow]; ring

theorem tail (S : Finset ℕ) (n t : ℕ) (h : Free S)
    (lo : ∀ x ∈ S, 32^n ≤ x) (hi : ∀ x ∈ S, x < 32^(n+t)) :
    ∑ x ∈ S, cost x ≤ 900*q^n := by
  induction t generalizing n S with
  | zero =>
    have e : S = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => (hi x hx).not_ge (lo x hx))
    rw [e,Finset.sum_empty]; unfold q; positivity
  | succ t ih =>
    let P := fun x => x < 32^(n+1)
    have a := shell (S.filter P) n (h.sub (Finset.filter_subset _ _))
      (fun x hx => lo x (Finset.mem_filter.mp hx).1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have b := ih (S.filter (fun x => ¬ P x)) (n+1) (h.sub (Finset.filter_subset _ _))
      (fun x hx => le_of_not_gt (Finset.mem_filter.mp hx).2)
      (fun x hx => by rw [show n+1+t=n+t.succ by omega];exact hi x (Finset.mem_filter.mp hx).1)
    rw [← Finset.sum_filter_add_sum_filter_not S P cost]
    refine (add_le_add a b).trans ?_
    rw [pow_succ]
    have nq : 0 ≤ q^n := by unfold q; positivity
    unfold q
    unfold q at nq
    linarith


def clock (y : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => clock y j + v2 (3*y j+1)

theorem odd_shift {a b x y : ℕ} (ox : x%2=1) (oy : y%2=1)
    (e : 2^a*x=2^b*y) : a=b ∧ x=y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using e
    | succ b => rw [pow_succ',mul_assoc,pow_zero,one_mul] at e; omega
  | succ a ih =>
    cases b with
    | zero => rw [pow_succ',mul_assoc,pow_zero,one_mul] at e; omega
    | succ b =>
      rw [pow_succ',pow_succ' 2 b,mul_assoc,mul_assoc] at e
      obtain ⟨h,k⟩ := ih (b:=b) (by omega)
      exact ⟨by omega,k⟩

theorem phase (y : ℕ → ℕ) (K i r : ℕ) (odd : ∀ t ≤ K, y t%2=1)
    (step : ∀ t < K, y (t+1)=U (y t)) (b : i+r ≤ K) :
    ∃ u a, u ≤ i+r ∧ F r (y i)=2^a*y u ∧ clock y i + r + a = clock y u := by
  induction r with
  | zero => exact ⟨i,0,le_rfl,by simp [F],rfl⟩
  | succ r ih =>
    obtain ⟨u,a,hu,e,ce⟩ := ih (by omega)
    change ∃ _ _, _ ∧ orbit T (r+1) _ = _ ∧ _
    rw [orbit_succ']
    change ∃ _ _, _ ∧ T (F r (y i)) = _ ∧ _
    rw [e]
    cases a with
    | zero =>
      have o := odd u (by omega)
      have v := one_le_v2_of_odd o
      obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show v2 (3*y u+1)≠0 by omega)
      refine ⟨u+1,a,by omega,?_,?_⟩
      · have h := U_spec (y u)
        rw [ha,pow_succ',mul_assoc,← step u (by omega)] at h
        rw [pow_zero,one_mul]
        unfold T
        split <;> omega
      · rw [clock,ha]; omega
    | succ a =>
      refine ⟨u,a,by omega,?_,by omega⟩
      rw [pow_succ',mul_assoc]
      unfold T
      split <;> omega

theorem clock_mono (y : ℕ → ℕ) (K : ℕ) (odd : ∀ t ≤ K, y t%2=1)
    (i j : ℕ) (ij : i < j) (hj : j ≤ K) : clock y i < clock y j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [clock]
    have h := one_le_v2_of_odd (odd j (by omega))
    rcases lt_or_eq_of_le (show i ≤ j by omega) with a|a
    · have := ih a (by omega); omega
    · rw [a]; omega

theorem forward_inj (y : ℕ → ℕ) (K r : ℕ) (odd : ∀ t ≤ K, y t%2=1)
    (step : ∀ t < K, y (t+1)=U (y t))
    (inj : ∀ i ≤ K, ∀ j ≤ K, y i=y j → i=j)
    {i j : ℕ} (hi : i+r ≤ K) (hj : j+r ≤ K)
    (h : F r (y i) = F r (y j)) : i=j := by
  obtain ⟨u,a,hu,x,c⟩ := phase y K i r odd step hi
  obtain ⟨v,b,hv,z,d⟩ := phase y K j r odd step hj
  rw [x,z] at h
  obtain ⟨he,hy⟩ := odd_shift (odd u (by omega)) (odd v (by omega)) h
  have huv := inj u (by omega) v (by omega) hy
  rw [huv] at c
  rcases lt_trichotomy i j with p|p|p
  · have := clock_mono y K odd i j p (by omega); omega
  · exact p
  · have := clock_mono y K odd j i p (by omega); omega

theorem packing_U (y : ℕ → ℕ) (K n : ℕ) (odd : ∀ t ≤ K, y t%2=1)
    (step : ∀ t < K, y (t+1)=U (y t))
    (inj : ∀ i ≤ K, ∀ j ≤ K, y i=y j → i=j) :
    ((Finset.range (K+1)).filter (fun i => y i < 32^n)).card ≤
      29^n + 2*27^n + 5*n := by
  let S := (Finset.range (K+1)).filter (fun i => y i < 32^n)
  let P := fun i => i+5*n ≤ K
  let A := S.filter P
  let B := S.filter (fun i => ¬ P i)
  have e : ∀ i ∈ A, i+5*n ≤ K := fun i h => (Finset.mem_filter.mp h).2
  have small : ∀ i ∈ A, y i < 32^n :=
    fun i h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have ha : A.card ≤ 29^n + 2*27^n := by
    have ie : Set.InjOn y ↑A := by
      intro i hi j hj eq
      have a := e i hi
      have b := e j hj
      exact inj i (by omega) j (by omega) eq
    rw [← Finset.card_image_of_injOn ie]
    apply packing_at
    · intro a ha b hb f
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      exact congrArg y (forward_inj y K (5*n) odd step inj (e i hi) (e j hj) f)
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact small i hi
  have hb : B.card ≤ 5*n := by
    have data (i : ℕ) (hi : i ∈ B) : i ≤ K ∧ K < i+5*n := by
      simp [B,S,P] at hi
      omega
    rw [← Finset.card_range (5*n)]
    apply Finset.card_le_card_of_injOn (fun i => K-i)
    · intro i hi
      have := data i hi
      apply Finset.mem_range.mpr
      dsimp
      omega
    · intro i hi j hj eq
      have a := data i hi
      have b := data j hj
      dsimp at eq
      omega
  have hc : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not P
  exact hc ▸ Nat.add_le_add ha hb

#print axioms packing_U
#print axioms tail

