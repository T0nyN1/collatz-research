import Coverage.TrioFlarePair
import Coverage.SevenRun
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flame_advance_of (S : type_of% @seven_run) (C : type_of% @Guard.climb) (P : type_of% @flare_pair)
    {v D f j b k : ℕ} (h : TailRow D 0 7 j b k)
    (hv : v+1=8^(D+1)*f) (hf : 0<f) :
    ∃ w, 0<w ∧ F j (9*w+2)=F (3*D+3) (9*v+2) ∧ 2<F j (9*w+2) ∧
         F j w=F (3*D+3) v ∧ 2<F j w := by
  have hv' : v+1=2^(3*(D+1))*f := by rw [pow_mul];exact hv
  have hl := (C hv').1
  have hu := S hv
  have he : 3*(D+1)=3*D+2+1 := by omega
  rw [he,pow_succ (3:ℕ) (3*D+2),mul_assoc] at hl
  have hh : 9*(9^(D+1)*f)=3^(2*D+3)*(3*f) := by
    rw [←mul_assoc,←pow_succ',show (9:ℕ)=3^2 by decide,←pow_mul,
        show 2*(D+1+1)=2*D+3+1 by omega,pow_succ,mul_assoc]
  rw [he,hh] at hu
  have hp : 0<3*f := by omega
  obtain ⟨w,_,hw,hg,hd⟩ := P (s:=0) h hp (Nat.zero_le k)
  simp only [Nat.sub_zero] at hg hd
  have ha : 27≤3^(2*D+3)*(3*f) :=
    le_trans (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤2*D+3))
      (Nat.le_mul_of_pos_right _ hp)
  have hb : 9≤3^(3*D+2)*(3*f) :=
    le_trans (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤3*D+2))
      (Nat.le_mul_of_pos_right _ hp)
  exact ⟨w,hw,Nat.add_right_cancel (hg.trans hu.symm),by omega,
    Nat.add_right_cancel (hd.trans hl.symm),by omega⟩

theorem flame_advance {v D f j b k : ℕ} (h : TailRow D 0 7 j b k)
    (hv : v+1=8^(D+1)*f) (hf : 0<f) :
    ∃ w, 0<w ∧ F j (9*w+2)=F (3*D+3) (9*v+2) ∧ 2<F j (9*w+2) ∧
         F j w=F (3*D+3) v ∧ 2<F j w :=
  flame_advance_of seven_run Guard.climb flare_pair h hv hf

end
end Coverage.Direct
