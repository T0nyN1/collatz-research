import Coverage.SpurResult
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


theorem spur_least_of (A : type_of% @spur_result)
    {x z m u : ℕ} (hx : LeastBad x) (hz : Bad z) (hl : 3*z<4*x+5)
    (h : z+5=8^(m+1)*u) (hu : u%2=1) : SpurShape (F (3*(m+1)) z) := by
  rcases A hl h hu with ⟨i,a,_,ha,j,he⟩|h'
  · have hb : Bad (F j a) := by rw [he];exact hz.along i
    exact False.elim (ha.not_ge (hx.2 a (Pay.bad_back (t:=j) hb)))
  exact h'

theorem spur_least {x z m u : ℕ} (hx : LeastBad x) (hz : Bad z) (hl : 3*z<4*x+5)
    (h : z+5=8^(m+1)*u) (hu : u%2=1) : SpurShape (F (3*(m+1)) z) :=
  spur_least_of spur_result hx hz hl h hu

theorem spur_start {x m u : ℕ} (hx : LeastBad x)
    (h : x+5=8^(m+1)*u) (hu : u%2=1) : SpurShape (F (3*(m+1)) x) :=
  spur_least hx hx.1 (by omega) h hu

end
end Coverage.Direct
