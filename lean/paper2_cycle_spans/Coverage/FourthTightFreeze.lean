import Coverage.FourthTightPath
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Finset

theorem tight_ratio (n : ℕ) : 2^(2*n/75)*53^n ≤ 54^n := by
  apply le_of_pow_le_pow_left₀ (n:=75) (by decide) (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]
  calc
    _ ≤ 2^(2*n)*53^(n*75) := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
    _ = (2^2*53^75)^n := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 75 n]
    _ ≤ (54^75)^n := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [←pow_mul,Nat.mul_comm 75 n]

theorem tight_size (n : ℕ) :
    2^(2*n/75+1)*(64*53^n/4^n) < 128*27^n/2^n+1 := by
  apply Nat.lt_of_mul_lt_mul_right (a:=4^n)
  calc
    _ ≤ 2^(2*n/75+1)*(64*53^n) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 128*(2^(2*n/75)*53^n) := by rw [pow_succ];ring
    _ ≤ 128*54^n := Nat.mul_le_mul_left _ (tight_ratio n)
    _ = 128*27^n*2^n := by rw [Nat.mul_assoc,←mul_pow,show (27:ℕ)*2=54 by decide]
    _ < _ := by
      rw [show (4:ℕ)^n=2^n*2^n by rw [←mul_pow];rfl,←Nat.mul_assoc]
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      rw [mul_comm _ (2^n)]
      exact Nat.lt_mul_div_succ _ (by positivity)

theorem freeze {M k : ℕ} {A : Type} [DecidableEq A] [Fintype A]
    (f : Fin M → A) (h : Fintype.card A*k < M) :
    ∃ e : Fin (k+1) ↪ Fin M, ∀ i j, f (e i)=f (e j) := by
  let cells := fun a => univ.filter (fun i => f i = a)
  have hs : (∑ a, (cells a).card) = M := by
    simp only [cells,card_filter]
    rw [sum_comm]
    simp
  have hh : ∃ a, k < (cells a).card := by
    by_contra! hn
    have hc := sum_le_sum (s:=univ) (fun a _ => hn a)
    rw [hs,sum_const,card_univ,smul_eq_mul] at hc
    exact h.not_ge hc
  obtain ⟨a,ha⟩ := hh
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k+1)) ≤ Fintype.card (cells a) by simpa using ha)
  exact ⟨e.trans (Function.Embedding.subtype _),fun i j =>
    (mem_filter.mp (e i).property).2.trans (mem_filter.mp (e j).property).2.symm⟩

theorem tight_freeze_of (Arg0 : type_of% @tight_size) {M n : ℕ} {S : Finset ℕ} (a : Fin M → ℕ → Bool)
    (hm : M = 128*27^n/2^n+1) (hs : S.card ≤ 2*n/75+1) :
    ∃ e : Fin (64*53^n/4^n+1) ↪ Fin M, ∀ i j, ∀ u ∈ S, a (e i) u = a (e j) u := by
  let f : Fin M → (S → Bool) := fun i u => a i u
  have hh : Fintype.card (S → Bool)*(64*53^n/4^n) < M := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,hm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs))
      (Arg0 n)
  obtain ⟨e,he⟩ := freeze f hh
  exact ⟨e,fun i j u hu => congrFun (he i j) ⟨u,hu⟩⟩

theorem tight_freeze {M n : ℕ} {S : Finset ℕ} (a : Fin M → ℕ → Bool)
    (hm : M = 128*27^n/2^n+1) (hs : S.card ≤ 2*n/75+1) :
    ∃ e : Fin (64*53^n/4^n+1) ↪ Fin M, ∀ i j, ∀ u ∈ S, a (e i) u = a (e j) u :=
  tight_freeze_of tight_size a hm hs

end Coverage.CoprimeAttack.Fourth
