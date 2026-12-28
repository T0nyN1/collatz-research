import Coverage.SpanHit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_class_of (N : type_of% @seven_run) (P : type_of% @span_hit) (S : type_of% @Coverage.shift)
    {x m D u : ℕ} (hx : 3*m≤x) (s : SpanData m D u)
    (hg : RollHit x (9*m+2)) (hw : 9^D*u%32=28) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le s.high
  subst D
  obtain ⟨k,hk⟩ : ∃ k,9^(1+d)*u=32*k+28 := ⟨9^(1+d)*u/32,by omega⟩
  have hn := N s.rise
  rw [hk] at hn
  have hb : F (3*(1+d)) (9*m+2)=245+2^5*(9*k) := by omega
  have ht := (S 5 245 (9*k)).2.2
  change F 5 _=F 5 245+3^odds 5 245*(9*k) at ht
  rw [show F 5 245=23 by decide,show odds 5 245=1 by decide] at ht
  have hj : RollHit x (27*k+23) := by
    refine hg.trans ⟨3*(1+d)+5,0,?_⟩
    rw [addF,hb,ht]
    change _=27*k+23
    ring
  apply P s hx (by omega : 0<27*k+23) hj (by decide : spanOK 1 5 5 (-20)=true)
  have he : 3^(5+2*d)*u=27*(9^(1+d)*u) := by
    rw [show 5+2*d=3+2*(1+d) by omega,pow_add,pow_mul,mul_assoc]
    norm_num
  rw [he,hk]
  push_cast
  ring

theorem span_class {x m D u : ℕ} (hx : 3*m≤x) (s : SpanData m D u)
    (hg : RollHit x (9*m+2)) (hw : 9^D*u%32=28) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a :=
  span_class_of seven_run span_hit Coverage.shift hx s hg hw

end
end Coverage.Direct
