import Coverage.FanAt
import Coverage.ThirdLoop
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem strip_fan_of (Arg0 : type_of% @odd_fan_run) {w j : ℕ} (h : 2^(2*j+1) ∣ 3*w+1) :
    ∃ a, 0<a ∧ a%2=1 ∧ w=oddFan j a ∧ F (2*j+1) w=T a := by
  induction j generalizing w with
  | zero =>
    norm_num at h
    exact ⟨w,by omega,by omega,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨q,hq⟩ := h
    rw [show 2*(j+1)+1=2+(2*j+1) by omega,pow_add,mul_assoc] at hq
    let v := w/4
    have hv : w=4*v+1 := by unfold v;omega
    have hg : 2^(2*j+1)∣3*v+1 := ⟨q,by omega⟩
    obtain ⟨a,ha,ho,he,_⟩ := ih hg
    have hw : w=oddFan (j+1) a := by rw [oddFan,←he,hv]
    exact ⟨a,ha,ho,hw,by rw [hw];exact (Arg0 ho _).2⟩

theorem strip_fan {w j : ℕ} (h : 2^(2*j+1) ∣ 3*w+1) :
    ∃ a, 0<a ∧ a%2=1 ∧ w=oddFan j a ∧ F (2*j+1) w=T a :=
  strip_fan_of odd_fan_run h

theorem strip_fan_drop_of (Arg0 : type_of% @strip_fan) (Arg1 : type_of% @odd_fan_value) {x i j : ℕ} (h : 2^(2*j+1) ∣ 3*F i x+1)
    (hl : 3*F i x+1<4^j*(3*x+1)) :
    ∃ a, 0<a ∧ a<x ∧ a%2=1 ∧ 3*F i x+1=4^j*(3*a+1) ∧ F (i+(2*j+1)) x=T a := by
  obtain ⟨a,ha,ho,he,hf⟩ := Arg0 h
  have hh : 3*F i x+1=4^j*(3*a+1) := by rw [he,Arg1]
  have := Nat.lt_of_mul_lt_mul_left (hh.symm.trans_lt hl)
  exact ⟨a,ha,by omega,ho,hh,by rw [addF,hf]⟩

theorem strip_fan_drop {x i j : ℕ} (h : 2^(2*j+1) ∣ 3*F i x+1)
    (hl : 3*F i x+1<4^j*(3*x+1)) :
    ∃ a, 0<a ∧ a<x ∧ a%2=1 ∧ 3*F i x+1=4^j*(3*a+1) ∧ F (i+(2*j+1)) x=T a :=
  strip_fan_drop_of strip_fan odd_fan_value h hl

theorem least_strip_fan_of (Arg0 : type_of% @strip_fan) (Arg1 : type_of% @odd_fan_value) {x w j : ℕ} (hx : LeastBad x) (hw : Bad w)
    (h : 2^(2*j+1) ∣ 3*w+1) : 4^j*(3*x+1)≤3*w+1 := by
  obtain ⟨a,_,_,he,hf⟩ := Arg0 h
  have hb : Bad a := Bad.prev (by rw [←hf];exact hw.along _)
  have ha := hx.2 _ hb
  rw [he,Arg1]
  exact Nat.mul_le_mul_left _ (by omega)

theorem least_strip_fan {x w j : ℕ} (hx : LeastBad x) (hw : Bad w)
    (h : 2^(2*j+1) ∣ 3*w+1) : 4^j*(3*x+1)≤3*w+1 :=
  least_strip_fan_of strip_fan odd_fan_value hx hw h

theorem four_strip_of (Arg0 : type_of% @least_strip_fan) {x w y e : ℕ} (hx : LeastBad x) (hw : Bad w) (hl : w≤4*x)
    (h : 2^e*y=3*w+1) : e≤2 := by
  by_contra! hn
  have hd : 2^(2*1+1) ∣ 3*w+1 := by
    rw [←h]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
  have := Arg0 hx hw hd
  omega

theorem four_strip {x w y e : ℕ} (hx : LeastBad x) (hw : Bad w) (hl : w≤4*x)
    (h : 2^e*y=3*w+1) : e≤2 :=
  four_strip_of least_strip_fan hx hw hl h

theorem four_middle_of (Arg0 : type_of% @strip_fan) {x w y e : ℕ} (hx : LeastBad x) (hw : Bad w) (hy : x≤y)
    (hl : 3*w+1<16*x) (h : 2^e*y=3*w+1) (he : 3≤e) :
    e=3 ∧ ∃ a, x≤a ∧ 3*a<4*x ∧ Bad a ∧ w=4*a+1 ∧ T a=y ∧ 3*x<2*y ∧ y<2*x := by
  have he' : e=3 := by
    by_contra! hn
    have hh : 16≤2^e := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤e by omega)
    have := Nat.mul_le_mul hh hy
    omega
  have hd : 2^(2*1+1) ∣ 3*w+1 := by rw [←h,he'];exact dvd_mul_right _ _
  obtain ⟨a,_,ho,hv,hf⟩ := Arg0 hd
  have hb : Bad a := Bad.prev (by rw [←hf];exact hw.along _)
  have ha := hx.2 _ hb
  change w=4*a+1 at hv
  rw [he'] at h
  have ht : 2*T a=3*a+1 := by unfold T;split <;>omega
  exact ⟨he',a,ha,by omega,hb,hv,by omega,by omega,by omega⟩

theorem four_middle {x w y e : ℕ} (hx : LeastBad x) (hw : Bad w) (hy : x≤y)
    (hl : 3*w+1<16*x) (h : 2^e*y=3*w+1) (he : 3≤e) :
    e=3 ∧ ∃ a, x≤a ∧ 3*a<4*x ∧ Bad a ∧ w=4*a+1 ∧ T a=y ∧ 3*x<2*y ∧ y<2*x :=
  four_middle_of strip_fan hx hw hy hl h he

end
end Coverage.Direct
