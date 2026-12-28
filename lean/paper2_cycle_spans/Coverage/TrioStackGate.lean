import Coverage.TrioStackRows

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem stack_bare_trace (t : ℕ) :
    F 7 (27*(128*t+79))=81*t+50 ∧ F 7 (128*t+79)=3*(81*t+50)+2 := by
  have hh := (Coverage.shift 7 2133 (27*t)).2.2
  have hl := (Coverage.shift 7 79 t).2.2
  change F 7 _=F 7 2133+_ at hh
  change F 7 _=F 7 79+_ at hl
  rw [show F 7 2133=50 by decide,show odds 7 2133=1 by decide] at hh
  rw [show F 7 79=152 by decide,show odds 7 79=5 by decide] at hl
  rw [show 27*(128*t+79)=2133+2^7*(27*t) by ring,
    show 128*t+79=79+2^7*t by ring,hh,hl]
  constructor <;> ring

theorem stack_offset_trace (t : ℕ) :
    F 9 (27*(512*t+297)+2)=81*t+47 ∧
      F 9 (512*t+297+2)=3*(81*t+47)+2 := by
  have hh := (Coverage.shift 9 8021 (27*t)).2.2
  have hl := (Coverage.shift 9 299 t).2.2
  change F 9 _=F 9 8021+_ at hh
  change F 9 _=F 9 299+_ at hl
  rw [show F 9 8021=47 by decide,show odds 9 8021=1 by decide] at hh
  rw [show F 9 299=143 by decide,show odds 9 299=5 by decide] at hl
  rw [show 27*(512*t+297)+2=8021+2^9*(27*t) by ring,
    show 512*t+297+2=299+2^9*t by ring,hh,hl]
  constructor <;> ring

theorem stack_fork {a r : ℕ} (hr : FirstEven a r) :
    (F r a%4=0 ∧ 4*F (r+2) a=F r a ∧ F (r+2) (3*a+2)=9*F (r+2) a+2) ∨
    (F r a%4=2 ∧ F (r+2) (3*a+2)=F (r+2) a) := by
  obtain ⟨b,hb⟩ := odd_power _ _ hr.2
  have hu := (Guard.climb hb).1
  have hd : 3*a+2+1=2^r*(3*b) := by rw [mul_left_comm,←hb];omega
  have hh := (Guard.climb hd).1
  rw [mul_left_comm,←hu] at hh
  rw [addF r 2,addF r 2,show F r (3*a+2)=3*F r a+2 by omega]
  exact (roll_one_down hr.1).2.imp id (fun h => ⟨h.1,h.2.2⟩)

theorem RollBase.stack_force {x m y z a r t : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hy : RollHit x y) (hn : ¬RollHit y z) (hf : F t y=a ∧ F t z=3*a+2)
    (ha : a%3=2) (hr : FirstEven a r) :
    F r a%4=0 ∧ 6*x+2≤F r a ∧ (0<r → 36*m+8≤F r a) := by
  have hg := hy.trans (show RollHit y a from ⟨t,0,hf.1⟩)
  have hh := hg.trans (show RollHit a (F (r+2) a) from ⟨r+2,0,rfl⟩)
  rcases stack_fork hr with ⟨he,h4,_⟩|⟨_,hm⟩
  · have ht : F r a%3=2 := by
      obtain ⟨b,hb⟩ := odd_power _ _ hr.2
      have hh := (Guard.climb hb).1
      cases r with
      | zero => exact ha
      | succ i =>
        rw [pow_succ',mul_assoc] at hh
        omega
    let u := F (r+2) a
    have hu : 4*u=F r a := h4
    have ho : u%3=2 := by omega
    have hit : RollHit u ((2*u-1)/3) := by
      refine ⟨0,1,?_⟩
      change u=T ((2*u-1)/3)
      unfold T
      split_ifs <;> omega
    have hb := hx.2 _ ((hh.trans hit).bad hx.1)
    refine ⟨he,by omega,?_⟩
    intro hp
    obtain ⟨b,hb⟩ := odd_power _ _ hr.2
    have hz := (Guard.climb hb).1
    have hb₃ : 3∣b := by
      apply ((by decide : Nat.Coprime 3 2).pow_right r).dvd_of_dvd_mul_left
      rw [←hb]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨d,hd⟩ := hb₃
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hp
    have hm : 9∣F r a+1 := by
      rw [hz,hi,pow_add,pow_one,hd]
      exact ⟨3^i*d,by ring⟩
    obtain ⟨l,hl⟩ := hm
    have hu₉ : u=9*(u/9)+2 := by omega
    have hh' : RollHit x (9*(u/9)+2) := by rw [←hu₉];exact hh
    have := h.least _ hh'
    omega
  exfalso
  apply hn
  exact (show RollHit y a from ⟨t,0,hf.1⟩).trans
    ((show RollHit a (3*a+2) from ⟨r+2,r+2,hm.symm⟩).trans ⟨0,t,hf.2.symm⟩)

end
end Coverage.GcdAttack.Trio

