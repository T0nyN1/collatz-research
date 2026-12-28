import Coverage.TrioPeakRow

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- The length of the climb is arbitrary. No low-height bound is used. -/
theorem peak_rise {y k u : ℕ} (h : y+1=2^(k+4)*u) :
    ∃ d, d+1=3^(k+1)*u ∧ F (k+4) y=27*d+26 ∧
      F (k+4) (y-5)=d ∧ F (k+4) (y-2)=3*d+2 := by
  have hm := (Guard.climb h).1
  have hy : y+1=16*(2^k*u) := by rw [h,pow_add];ring
  have h₁ : F 4 (y-5)+1=2^k*(3*u) := by
    rw [show (2:ℕ)^k*(3*u)=3*(2^k*u) by ring]
    change T (T (T (T (y-5))))+1=_
    unfold T
    split_ifs <;> omega
  have h₂ : F 4 (y-2)+1=2^k*(9*u) := by
    rw [show (2:ℕ)^k*(9*u)=9*(2^k*u) by ring]
    change T (T (T (T (y-2))))+1=_
    unfold T
    split_ifs <;> omega
  have ha := (Guard.climb h₁).1
  have hb := (Guard.climb h₂).1
  rw [←addF,add_comm 4,mul_left_comm (3^k)] at ha hb
  rw [pow_add,show (3:ℕ)^k*3^4*u=81*(3^k*u) by ring] at hm
  refine ⟨F (k+4) (y-5),?_,by omega,rfl,by omega⟩
  rw [pow_succ',mul_assoc]
  omega

set_option maxRecDepth 4096 in
theorem peak_bridge {d v : ℕ} (hd : d=680830863939771970552+2^72*v) :
    PeakPort.high.view (F 72 (27*d+26)) (F 72 d) (F 72 (3*d+2)) := by
  have lift (b q : ℕ) : F 72 (b+2^72*q)=F 72 b+3^odds 72 b*q :=
    (Coverage.shift 72 b q).2.2
  have h₁ : F 72 (27*d+26)=141975940780647784993+3^41*(27*v) := by
    rw [show 27*d+26=18382433326373843204930+2^72*(27*v) by omega,lift,
      show F 72 18382433326373843204930=141975940780647784993 by decide,
      show odds 72 18382433326373843204930=41 by decide]
  have h₂ : F 72 d=3833350401077490194945+3^47*v := by
    rw [hd,lift,show F 72 680830863939771970552=3833350401077490194945 by decide,
        show odds 72 680830863939771970552=47 by decide]
  have h₃ : F 72 (3*d+2)=1277783467025830064981+3^45*(3*v) := by
    rw [show 3*d+2=2042492591819315911658+2^72*(3*v) by omega,lift,
        show F 72 2042492591819315911658=1277783467025830064981 by decide,
        show odds 72 2042492591819315911658=45 by decide]
  right
  simp only [PeakPort.left,PeakPort.right]
  omega

theorem peak_boost_of (Arg0 : type_of% @peak_rise) (Arg1 : type_of% @peak_bridge) {y k u v a b : ℕ} (h : y+1=2^(k+4)*u)
    (hc : 3^(k+1)*u=680830863939771970553+2^72*v) (hp : PeakPort.low.view y a b) :
    PeakPort.high.view (F (k+76) y) (F (k+76) a) (F (k+76) b) := by
  obtain ⟨d,hd,hm,ha,hb⟩ := Arg0 h
  have he := Arg1 (d:=d) (v:=v) (by omega)
  rw [show k+76=k+4+72 by omega,addF (k+4) 72,addF (k+4) 72,addF (k+4) 72,hm]
  simp only [PeakPort.view,PeakPort.left,PeakPort.right] at hp
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [ha,hb]
  · exact he
  · exact PeakPort.view_swap he

theorem peak_boost {y k u v a b : ℕ} (h : y+1=2^(k+4)*u)
    (hc : 3^(k+1)*u=680830863939771970553+2^72*v) (hp : PeakPort.low.view y a b) :
    PeakPort.high.view (F (k+76) y) (F (k+76) a) (F (k+76) b) :=
  peak_boost_of peak_rise peak_bridge h hc hp

end
end Coverage.GcdAttack.Trio

