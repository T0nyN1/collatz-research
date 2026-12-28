import Coverage.NegFiveRun
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
private theorem neg_five_four (v : ℕ) : F 4 (16*v) = v := by
  have he (n : ℕ) : T (2*n)=n := by unfold T;split <;> omega
  change T (T (T (T (16*v))))=v
  rw [show 16*v=2*(2*(2*(2*v))) by omega,he,he,he,he]

theorem neg_five_pair_of (D : type_of% @neg_five_run) {x u m w : ℕ} (h : x + 5 = 8^(m+1)*u)
    (hd : 9^(m+1)*u = 32*w+5) :
    ∃ a, 0 < a ∧ 4*a+15=x ∧ F (3*(m+1)+3) a = w ∧ F (3*(m+1)+5) x = w := by
  have hx := D h
  rw [pow_succ',mul_assoc] at h hd
  have hu : 0 < u := by by_contra! hn;rw [show u=0 by omega,mul_zero] at h;omega
  have h₈ : 3 ≤ 8^m*u := by
    cases m with
    | zero => simp only [pow_zero,one_mul] at hd ⊢; omega
    | succ n =>
      rw [pow_succ',mul_assoc]
      have : 0 < 8^n*u := by positivity
      omega
  let a := 2*(8^m*u)-5
  have ha : a+5 = 8^m*(2*u) := by
    rw [show 8^m*(2*u)=2*(8^m*u) by ring]
    unfold a; omega
  refine ⟨a,by unfold a;omega,by unfold a;omega,?_,?_⟩
  · have hz := D ha
    rw [show 9^m*(2*u)=2*(9^m*u) by ring] at hz
    rw [show 3*(m+1)+3=3*m+6 by omega,addF]
    generalize F (3*m) a = z at hz ⊢
    have hh : 3*T z + 16 = 32*w := by unfold T; split <;> omega
    rw [show (6:ℕ)=1+(4+1) by decide,addF 1,addF 4]
    change T (F 4 (T z)) = w
    generalize T z = d at hh ⊢
    have hdv : d=16*(d/16) := by omega
    rw [hdv,neg_five_four]
    unfold T;split <;> omega
  · rw [addF (3*(m+1))]
    rw [pow_succ',mul_assoc] at hx
    generalize F (3*(m+1)) x = z at hx ⊢
    rw [show (5:ℕ)=4+1 by decide,addF 4,show z=16*(2*w) by omega,neg_five_four]
    change T (2*w) = w
    unfold T;split <;> omega

theorem neg_five_pair {x u m w : ℕ} (h : x + 5 = 8^(m+1)*u)
    (hd : 9^(m+1)*u = 32*w+5) :
    ∃ a, 0 < a ∧ 4*a+15=x ∧ F (3*(m+1)+3) a = w ∧ F (3*(m+1)+5) x = w :=
  neg_five_pair_of neg_five_run h hd
end
end Coverage.Direct
