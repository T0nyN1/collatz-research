import Coverage.LowTime
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def LowUpper (x n m : ℕ) : Prop :=
  ∃ k, k≤2*m ∧ LowBand x n 0 k ∧ arcTick n k≤4*m ∧
    arcOdd n k%4=3 ∧ (T (arcOdd n k))%2=1 ∧
    2*x≤T (arcOdd n k) ∧ T (arcOdd n k)<3*x

private theorem low_next {x n m k : ℕ} (hn : 0<n)
    (hk : k≤2*m) (hb : LowBand x n 0 k) (ht : arcTick n k≤4*m)
    (hd : ∀ t≤4*m+3, x≤F t n) (hu : ¬LowUpper x n m) :
    x≤arcOdd n (k+1) ∧ arcOdd n (k+1)<2*x := by
  obtain ⟨hc,ho⟩ := arc_tick_spec hn k
  have hv := hb k le_rfl
  rw [Nat.zero_add] at hv
  let t := arcTick n k
  let b := arcOdd n k
  have h₁ : F (t+1) n=T b := by rw [addF];rfl
  have h₂ : F (t+2) n=T (T b) := by rw [addF];rfl
  have h₃ : F (t+3) n=T (T (T b)) := by rw [addF];rfl
  have hc' : odds (t+1) n=k+1 := by
    change odds (arcTick n k) n+arcOdd n k%2=k+1
    rw [hc,ho]
  have he : 2*T b=3*b+1 := by
    change b%2=1 at ho
    unfold T
    split <;> omega
  have hlow : x≤b ∧ b<2*x := hv
  have hb' : t≤4*m := ht
  rcases Nat.mod_two_eq_zero_or_one (T b) with hy|hy
  · have ha : 2*T (T b)=T b := by
      rw [T,ite_eq_left hy]
      omega
    have hno : T (T b)%2=1 := by
      rcases Nat.mod_two_eq_zero_or_one (T (T b)) with h|h
      · have hh := hd (t+3) (by omega)
        rw [h₃,T,ite_eq_left h] at hh
        omega
      exact h
    have hj : odds (t+2) n=k+1 := by
      change odds (t+1) n+F (t+1) n%2=k+1
      rw [hc',h₁,hy,Nat.add_zero]
    have h' := arc_unique hn hj (h₂.symm ▸ hno : F (t+2) n%2=1)
    have hh := hd (t+2) (by omega)
    rw [h₂] at hh
    rw [arcOdd,h',h₂]
    omega
  have h' := arc_unique hn hc' (h₁.symm ▸ hy : F (t+1) n%2=1)
  have hh := hd (t+1) (by omega)
  rw [h₁] at hh
  rw [arcOdd,h',h₁]
  refine ⟨hh,?_⟩
  by_contra! hh'
  exact hu ⟨k,hk,hb,ht,show b%4=3 by omega,hy,hh',show T b<3*x by omega⟩

theorem low_door_of (L : type_of% @low_leave) (S : type_of% @low_time)
    {x n m : ℕ} (hx : 1<x) (hm : x≤3^m) (hl : x≤n) (hh : n<2*x) (ho : n%2=1) :
    (∃ t≤4*m+3, 0<F t n ∧ F t n<x) ∨ LowUpper x n m := by
  have hn : 0<n := by omega
  by_contra! h
  have hd (t : ℕ) (ht : t≤4*m+3) : x≤F t n := h.1 t ht (posF hn t)
  have all (k : ℕ) (hk : k≤2*m+1) : LowBand x n 0 k := by
    induction k with
    | zero =>
      intro r hr
      have hv : arcTick n 0=0 := arc_unique hn rfl ho
      rw [show r=0 by omega,Nat.zero_add,arcOdd,hv]
      exact ⟨hl,hh⟩
    | succ k ih =>
      have hb := ih (by omega)
      have ht := S hn ho k hb
      have hn' := low_next hn (by omega : k≤2*m) hb (by omega) hd h.2
      intro r hr
      rcases hr.eq_or_lt with he|he
      · rw [he,Nat.zero_add]
        exact hn'
      exact hb _ (by omega)
  obtain ⟨i,hi,hu⟩ := L hn (.inl hx) hm
  have hv := all _ le_rfl i hi
  rw [Nat.zero_add] at hv
  omega

theorem low_door {x n m : ℕ} (hx : 1<x) (hm : x≤3^m)
    (hl : x≤n) (hh : n<2*x) (ho : n%2=1) :
    (∃ t≤4*m+3, 0<F t n ∧ F t n<x) ∨ LowUpper x n m :=
  low_door_of low_leave low_time hx hm hl hh ho

end
end Coverage.Direct
