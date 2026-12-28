import Coverage.SpanBoth
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def spanOK (D : ℕ) : ℕ → ℕ → ℤ → Bool
  | 0,e,c => decide (SpanAtom D e c)
  | t+1,e,c =>
    let b := (c-2^t)/3
    spanOK D t e c || (decide (0<e ∧ c=3*b+2^t) &&
      (spanOK D t (e-1) b || (spanOK D t (e-1) (b-2^t) && spanOK D t e (3*b+2^(t+1)))))

theorem span_check_of (B : type_of% @span_basis) (E : type_of% @span_even) (N : type_of% @span_next) (P : type_of% @span_both)
    {m D u d t e : ℕ} {c : ℤ} (s : SpanData m (D+d) u)
    (h : spanOK D t e c=true) : SpanCan (3*m) t (3^(e+2*d)*u) c := by
  induction t generalizing e c with
  | zero =>
    apply B s
    simp only [spanOK,decide_eq_true_eq] at h
    unfold SpanAtom at *
    omega
  | succ t ih =>
    let b := (c-2^t)/3
    have h₀ : spanOK D t e c=true ∨ ((0<e ∧ c=3*b+2^t) ∧
        (spanOK D t (e-1) b=true ∨ (spanOK D t (e-1) (b-2^t)=true ∧
        spanOK D t e (3*b+2^(t+1))=true))) := by
      simpa only [spanOK, Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,b] using h
    rcases h₀ with hc|⟨⟨hp,hc⟩,hs⟩
    · exact E (ih hc)
    have he : 3^(e+2*d)*u=3*(3^(e-1+2*d)*u) := by
      rw [←mul_assoc,←pow_succ',show e-1+2*d+1=e+2*d by omega]
    rw [he,hc]
    rcases hs with hr|⟨hl,hh⟩
    · exact N (ih hr)
    have hu := ih hh
    rw [he] at hu
    exact P (by have := s.large;omega) (ih hl) hu

theorem span_check {m D u d t e : ℕ} {c : ℤ} (s : SpanData m (D+d) u)
    (h : spanOK D t e c=true) : SpanCan (3*m) t (3^(e+2*d)*u) c :=
  span_check_of span_basis span_even span_next span_both s h

end
end Coverage.Direct
