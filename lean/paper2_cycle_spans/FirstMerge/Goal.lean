import FirstMerge.Cheap
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace FirstMerge
open Collatz InverseOpt InverseBudget InverseBarrier

def AllReachOne : Prop := ∀ x : ℕ, 0<x → ∃ t, orbit collatz t x=1

def NoOtherCycle : Prop :=
  ∀ y p : ℕ, 0<y → 0<p → F p y=y → ∃ j, F j y=1

/-- Includes all competitors of no more than t odd steps, even with an
    unrestricted number of divisions. The actual primary prefix is allowed. -/
def Candidate (x : ℕ) : Prop :=
  1<x ∧ x%4=3 ∧ x%3≠2 ∧
  ∀ t a s : ℕ, 2^t≤x → F s a=F t x → odds s a≤t → x≤a

variable {x : ℕ}

theorem least_candidate (b : LeastBad x) : Candidate x := by
  have l := b.1.1
  have u : x≠1 := b.1.2 0
  have r := b.2 _ b.1.next
  have q := b.2 _ b.1.next.next
  refine ⟨by omega,?_,?_,?_⟩
  · unfold T at r q
    split_ifs at r q <;> omega
  · intro c
    let a := (2*x-1)/3
    have e : T a=x := by unfold T a; split <;> omega
    have k := b.2 a (Bad.prev (by rw [e]; exact b.1))
    unfold a at k
    omega
  · intro t a s _ e _
    apply b.2
    apply bad_orig (E:=s)
    rw [e]
    exact b.1.along t

theorem ordinary_of_short (t : ℕ) (e : F t x=1) : ∃ n, orbit collatz n x=1 := by
  induction t generalizing x with
  | zero => exact ⟨0,e⟩
  | succ t ih =>
    obtain ⟨n,h⟩ := ih (x:=T x) e
    by_cases o : x%2=0
    · have v : collatz x=T x := by simp [collatz,T,o]
      exact ⟨n+1,show orbit collatz n (collatz x)=1 by rwa [v]⟩
    · have v : collatz (collatz x)=T x := by unfold collatz T; split_ifs <;> omega
      exact ⟨n+1+1,show orbit collatz n (collatz (collatz x))=1 by rwa [v]⟩

theorem bad_ordinary (b : Bad x) (n : ℕ) : orbit collatz n x≠1 := by
  induction n generalizing x with
  | zero => exact b.2 0
  | succ n ih =>
    apply ih (x:=collatz x)
    by_cases o : x%2=0
    · rw [show collatz x=T x by simp [collatz,T,o]]
      exact b.next
    · rw [show collatz x=2^1*T x by unfold collatz T; split_ifs; omega]
      exact b.next.doubles 1

theorem short_of_all (a : AllReachOne) (p : 0<x) : ∃ t, F t x=1 := by
  by_contra! fail
  obtain ⟨n,e⟩ := a x p
  exact bad_ordinary (x:=x) ⟨p,fail⟩ n e

theorem repeat_one {t : ℕ} (e : F t x=1) : ¬Fresh x := by
  have v : F (t+2) x=F t x := by rw [addF,e]; rfl
  intro inj
  have := inj v
  omega

theorem solve (cy : NoOtherCycle) (esc : ∀ z, Candidate z → ¬Fresh z) :
    AllReachOne := by
  classical
  by_contra fail
  unfold AllReachOne at fail
  push Not at fail
  obtain ⟨a,p,u⟩ := fail
  have ex : ∃ z, Bad z :=
    ⟨a,p,fun t e => by obtain ⟨n,h⟩ := ordinary_of_short t e; exact u n h⟩
  let m := Nat.find ex
  have b : LeastBad m := ⟨Nat.find_spec ex,fun _ => Nat.find_min' ex⟩
  obtain ⟨i,q,l,_,e⟩ := periodic_odd b.1.1 (esc m (least_candidate b))
  obtain ⟨j,g⟩ := cy _ q (posF b.1.1 i) l e
  exact (b.1.along i).2 j g

theorem full_criterion :
    AllReachOne ↔ NoOtherCycle ∧ ∀ z, Candidate z → Rich z := by
  constructor
  · intro a
    exact ⟨fun _ _ p _ _ => short_of_all a p,fun z c => by
      have p : 0<z := Nat.zero_lt_of_lt c.1
      obtain ⟨t,e⟩ := short_of_all a p
      exact (rich_iff p).mpr (repeat_one e)⟩
  · rintro ⟨cy,esc⟩
    exact solve cy fun z c => (esc z c).repeat (Nat.zero_lt_of_lt c.1)

theorem cert_suffices (cy : NoOtherCycle) (esc : ∀ z, Candidate z → Cert z) :
    AllReachOne := solve cy fun z c => (esc z c).repeat (Nat.zero_lt_of_lt c.1)

#print axioms full_criterion
end FirstMerge
