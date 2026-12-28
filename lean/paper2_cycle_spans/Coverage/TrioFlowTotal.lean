import Coverage.TrioFlowClass

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem flow_out_up {s v u r : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hu : u%2=1) (hr : FirstEven (3^s*u) r) (he : F r (3^s*u)%4=2) :
    FlowOutcome v := by
  have hu' : 0<u := by omega
  obtain ⟨hc,hl⟩ := flow_pending_charge hs hv rfl (by positivity : 0<3^(s-1)*u) le_rfl
  exact Or.inr (Or.inl ⟨_,_,_,_,by omega,hl,hc,flow_pending_up hs hv hu rfl hr he⟩)

theorem flow_first_one {a : ℕ} (ha : a%8=1) : FirstEven a 1 ∧ F 1 a%4=2 := by
  have hh : F 1 a%4=2 := by change T a%4=2;unfold T;split_ifs <;> omega
  refine ⟨⟨by omega,?_⟩,hh⟩
  intro i hi
  rw [show i=0 by omega]
  change a%2=1
  omega

theorem flow_first_two {a : ℕ} (ha : a%16=11) : FirstEven a 2 ∧ F 2 a%4=2 := by
  have hh : F 2 a%4=2 := by change T (T a)%4=2;unfold T;split_ifs <;> omega
  refine ⟨⟨by omega,?_⟩,hh⟩
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · change a%2=1
    omega
  · change T a%2=1
    unfold T
    split_ifs <;> omega

/-- No constraint on the odd part of the starting block. -/
theorem flow_total {s v u : ℕ} (hs : 5≤s) (hv : v=4^s*u+1) (hu : u%2=1) :
    FlowOutcome v := by
  let p := 3^(s-1)*u
  have hp : 3^(s-1)*u=p := rfl
  have ho : p%2=1 := by rw [←hp,Nat.mul_mod,hu,Nat.pow_mod];norm_num
  have hg : 1<p := by
    have hk : 3^1≤3^(s-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hl := Nat.mul_le_mul hk (by omega : 1≤u)
    norm_num at hl
    omega
  have ha : 3^s*u=3*p := by
    rw [←hp,←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤s)]
  by_cases ht : p%4=3
  · by_cases he : 3^s*u%8=1
    · obtain ⟨hr,hf⟩ := flow_first_one he
      exact flow_out_up hs hv hu hr hf
    · have hd : 3^s*u=4^1*(3^s*u/4)+1 := by rw [pow_one];omega
      exact flow_out_primary hs hv hu (by decide) hd (by omega)
  by_cases hf : p%8=5
  · obtain ⟨r,hr⟩ := first_even (3^s*u)
    by_cases he : F r (3^s*u)%4=2
    · exact flow_out_up hs hv hu hr he
    have hh : F r (3^s*u)%4=0 := by have := hr.1;omega
    have hd : 3^(s-1)*u=4*(p/4)+1 := by omega
    have hq := flow_pending_down hs hv hu hd (by omega) hr hh
    obtain ⟨hc,hl⟩ := flow_pending_charge hs hv hp (by omega : 0<p/4) (by omega)
    exact Or.inr (Or.inl ⟨_,_,_,_,by omega,hl,hc,hq⟩)
  by_cases he : p%16=9
  · obtain ⟨hr,hi⟩ := flow_first_two (by omega : 3^s*u%16=11)
    exact flow_out_up hs hv hu hr hi
  have hz : (p-1)/16≠0 := by omega
  obtain ⟨k,b,hb,hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz 4 (by decide)
  have hd : 3^(s-1)*u=4^(2+k)*b+1 := by
    rw [pow_add,mul_assoc,←hk,hp]
    norm_num
    omega
  exact flow_out_adj hs hv hu (by omega) hd hb

end
end Coverage.GcdAttack.Trio

