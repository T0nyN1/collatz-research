import Coverage.ArcQuiet
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def arcDiff (k : ℕ) (f : ℕ → ℤ) (r : ℕ) : ℤ := f r - f (r-k)

def arcChain (h : ℕ) : List ℕ → (ℕ → ℤ) → ℕ → ℤ
  | [] => id
  | k :: ks => fun f => arcDiff (k*h) (arcChain h ks f)

theorem arc_comm (h j : ℕ) (ks : List ℕ) (f : ℕ → ℤ) :
    arcChain h ks (arcDiff j f) = arcDiff j (arcChain h ks f) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    funext r
    simp only [arcChain,ih]
    unfold arcDiff
    rw [Nat.sub_sub,Nat.sub_sub,add_comm (k*h) j]
    ring

theorem arc_telescope {f : ℕ → ℤ} {m q k : ℕ} (h : ℕ)
    (hz : ∀ r < q, m ≤ r → arcDiff k f r=0) :
    ∀ r < q, m+k*h ≤ r → arcDiff (k*h) f r=0 := by
  induction h with
  | zero => simp [arcDiff]
  | succ h ih =>
    intro r hr hm
    rw [Nat.mul_succ] at hm ⊢
    have h0 := hz r hr (by omega)
    have h1 := ih (r-k) (by omega) (by omega)
    unfold arcDiff at *
    rw [Nat.sub_sub,add_comm k (k*h)] at h1
    omega

theorem arc_dilate_list {m q : ℕ} (h : ℕ) (ks : List ℕ) (f : ℕ → ℤ)
    (hz : ∀ r < q, m ≤ r → arcChain 1 ks f r=0) :
    ∀ r < q, m+ks.sum*h ≤ r → arcChain h ks f r=0 := by
  induction ks generalizing f with
  | nil => simpa [arcChain] using hz
  | cons k ks ih =>
    have hg := ih (arcDiff k f) (by
      intro r hr hm
      rw [arc_comm]
      simpa only [arcChain,mul_one] using hz r hr hm)
    rw [arc_comm] at hg
    intro r hr hm
    simp only [List.sum_cons,add_mul] at hm
    exact arc_telescope h hg r hr (by omega)

set_option maxHeartbeats 2000000 in
theorem arc_expand (h : ℕ) (f : ℕ → ℤ) (r : ℕ) :
    arcChain h [1,1,2,3,4,5] f r = arcWide h f r := by
  simp only [arcChain,arcWide,arcDiff,id_eq,Nat.sub_sub,←add_mul,
    Nat.reduceAdd,zero_mul,tsub_zero]
  ring

theorem arc_dilate {m q : ℕ} {f : ℕ → ℤ} (h : ℕ)
    (hz : ∀ r < q, m ≤ r → arcWide 1 f r=0) :
    ∀ r < q, m+16*h ≤ r → arcWide h f r=0 := by
  intro r hr hm
  rw [←arc_expand]
  exact arc_dilate_list (m:=m) h _ f
    (fun s hs he => by rw [arc_expand]; exact hz s hs he) r hr hm
end
end Coverage.Direct
