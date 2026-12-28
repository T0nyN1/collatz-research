import Coverage.SpanCheck
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_hit_of (C : type_of% @span_check) (J : type_of% @RollHit.trans)
    {m D d u t e x y : ℕ} {c : ℤ} (s : SpanData m (D+d) u)
    (hx : 3*m≤x) (hy : 0<y) (hg : RollHit x y)
    (h : spanOK D t e c=true) (he : (2:ℤ)^t*y=↑(3^(e+2*d)*u:ℕ)+c) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a := by
  obtain ⟨a,ha,hl,hg'⟩ := C s h y hy he
  exact ⟨a,ha,by omega,J hg hg'⟩

theorem span_hit {m D d u t e x y : ℕ} {c : ℤ} (s : SpanData m (D+d) u)
    (hx : 3*m≤x) (hy : 0<y) (hg : RollHit x y)
    (h : spanOK D t e c=true) (he : (2:ℤ)^t*y=↑(3^(e+2*d)*u:ℕ)+c) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a :=
  span_hit_of span_check RollHit.trans s hx hy hg h he

end
end Coverage.Direct
