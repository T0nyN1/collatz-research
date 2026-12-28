import Coverage.AltLeast

namespace Coverage.RayAttack.Runaway
open Coverage.Direct Coverage.GcdAttack.Trio Collatz InverseBudget InverseOpt
  InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
set_option autoImplicit false
noncomputable section

/-- Lift a genuine finite calculation, keeping both the short and odd clocks. -/
theorem pay_lift_of (S : type_of% @Coverage.shift)
    {t a b h w : ℕ} (he : F t a=b) (hh : odds t a=h) :
    F t (a+2^t*w)=b+3^h*w ∧ odds t (a+2^t*w)=h := by
  obtain ⟨_,ho,hf⟩ := S t a w
  change F t (a+2^t*w)=F t a+3^odds t a*w at hf
  exact ⟨by rw [hf,he,hh],ho.trans hh⟩

theorem pay_lift {t a b h w : ℕ} (he : F t a=b) (hh : odds t a=h) :
    F t (a+2^t*w)=b+3^h*w ∧ odds t (a+2^t*w)=h :=
  pay_lift_of Coverage.shift he hh


end
end Coverage.RayAttack.Runaway

