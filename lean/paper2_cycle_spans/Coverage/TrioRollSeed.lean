import Coverage.FirstFork

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- A real intersection. The two clocks need not be equal. -/
def RollHit (a b : ℕ) : Prop := ∃ i j, F i a=F j b

theorem RollHit.refl (a : ℕ) : RollHit a a := ⟨0,0,rfl⟩

theorem RollHit.symm {a b : ℕ} (h : RollHit a b) : RollHit b a := by
  obtain ⟨i,j,he⟩ := h
  exact ⟨j,i,he.symm⟩

theorem RollHit.trans {a b c : ℕ} (h : RollHit a b) (g : RollHit b c) : RollHit a c := by
  obtain ⟨i,j,he⟩ := h
  obtain ⟨k,l,hg⟩ := g
  refine ⟨i+k,l+j,?_⟩
  rw [addF i k,addF l j,he,←hg,←addF,←addF,add_comm j]

theorem RollHit.bad {a b : ℕ} (h : RollHit a b) (ha : Bad a) : Bad b := by
  obtain ⟨i,j,he⟩ := h
  have hb : Bad (F j b) := by rw [←he];exact ha.along i
  exact Pay.bad_back (t:=j) hb

theorem roll_seed_of (Arg0 : type_of% @first_fork) {n : ℕ} (hn : 0<n) : ∃ w, 3*w≤n ∧ RollHit n (9*w+2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he|ho
    · obtain ⟨w,hw,hb⟩ := ih (n/2) (by omega) (by omega)
      have ha : RollHit n (n/2) := by
        refine ⟨1,0,?_⟩
        change T n=n/2
        rw [T,ite_eq_left he]
      exact ⟨w,by omega,ha.trans hb⟩
    by_cases h₁ : n%3=1
    · refine ⟨n/6,by omega,1,0,?_⟩
      change T n=9*(n/6)+2
      unfold T
      split_ifs <;> omega
    by_cases h₂ : n%3=2
    · let a := (2*n-1)/3
      have he : 3*a+1=2*n := by unfold a;omega
      obtain ⟨w,hw,hb⟩ := ih a (by omega) (by omega)
      have ha : RollHit n a := by
        refine ⟨0,1,?_⟩
        change n=T a
        unfold T
        split_ifs <;> omega
      exact ⟨w,by omega,ha.trans hb⟩
    obtain ⟨r,hr⟩ := first_even n
    rcases (Arg0 (by omega : 1<n) ho hr).2 with ⟨_,hf⟩|⟨_,hf⟩
    · obtain ⟨w,hw,hb⟩ := ih (n/2) (by omega) (by omega)
      have ha : RollHit n (n/2) := ⟨r+2,r+1,hf.symm⟩
      exact ⟨w,by omega,ha.trans hb⟩
    have ht : F 1 (2*n+1)=9*(n/3)+2 := by
      change T (2*n+1)=_
      unfold T
      split_ifs <;> omega
    rw [show r+3=1+(r+2) by omega,addF 1 (r+2),ht] at hf
    exact ⟨n/3,by omega,r+2,r+2,hf.symm⟩

theorem roll_seed {n : ℕ} (hn : 0<n) : ∃ w, 3*w≤n ∧ RollHit n (9*w+2) :=
  roll_seed_of first_fork hn

theorem roll_even_of (Arg0 : type_of% @roll_seed) {v : ℕ} (hv : 0<v) (he : v%2=0) :
    ∃ w, w<v ∧ RollHit (9*v+2) (9*w+2) := by
  by_cases h₄ : v%4=0
  · refine ⟨3*(v/4),by omega,2,0,?_⟩
    change T (T (9*v+2))=9*(3*(v/4))+2
    unfold T
    split_ifs <;> omega
  let a := 3*(v/2)
  have ha : 0<a := by unfold a;omega
  have hh : RollHit (9*v+2) a := by
    refine ⟨2,1,?_⟩
    change T (T (9*v+2))=T (3*(v/2))
    unfold T
    split_ifs <;> omega
  obtain ⟨w,hw,hb⟩ := Arg0 ha
  exact ⟨w,by unfold a at hw;omega,hh.trans hb⟩

theorem roll_even {v : ℕ} (hv : 0<v) (he : v%2=0) :
    ∃ w, w<v ∧ RollHit (9*v+2) (9*w+2) :=
  roll_even_of roll_seed hv he

theorem roll_odd_of (Arg0 : type_of% @roll_seed) (Arg1 : type_of% @roll_even) {n : ℕ} (hn : 0<n) :
    ∃ v, (v=0 ∨ v%2=1) ∧ 3*v≤n ∧ RollHit n (9*v+2) := by
  classical
  have ex := Arg0 hn
  let v := Nat.find ex
  obtain ⟨hv,hh⟩ : 3*v≤n ∧ RollHit n (9*v+2) := Nat.find_spec ex
  refine ⟨v,?_,hv,hh⟩
  by_contra! h
  obtain ⟨w,hw,hm⟩ := Arg1 (by omega : 0<v) (by omega)
  exact Nat.find_min ex hw ⟨by omega,hh.trans hm⟩

theorem roll_odd {n : ℕ} (hn : 0<n) :
    ∃ v, (v=0 ∨ v%2=1) ∧ 3*v≤n ∧ RollHit n (9*v+2) :=
  roll_odd_of roll_seed roll_even hn

end
end Coverage.GcdAttack.Trio

