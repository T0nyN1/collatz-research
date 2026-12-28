import Coverage.Life
namespace Coverage.Pay
open Nat
/-- Nonnegative affine value v - g*delta, where v=a/c and g=b/c.
    The cap for delta is an upward rounding to d/256. -/
structure Ticket where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def up (x y : ℕ) : ℕ := (x+y-1)/y

theorem up_ge (x : ℕ) {y : ℕ} (hy : 0 < y) : x ≤ y*up x y := by
  have h := Nat.lt_mul_div_succ (x+y-1) hy
  rw [Nat.mul_succ] at h
  unfold up;omega

def start : Ticket := ⟨6,1,1,1792⟩

def take (a b c d : ℕ) : Ticket :=
  ⟨a,b,c,min d (up (256*(a-6*c)) b)⟩

def e (w : Ticket) := take w.a w.b (2*w.c) w.d
def f (w : Ticket) := take (3073*(w.a+w.c)) (3073*w.b) (2048*w.c) w.d

noncomputable section
def v (w : Ticket) : ℝ := (w.a:ℝ) / w.c
def g (w : Ticket) : ℝ := (w.b:ℝ) / w.c
def fee (w : Ticket) : ℝ := (w.d:ℝ) / 256
def pot (w : Ticket) : ℝ := fee w * life (v w)

def Sound (w : Ticket) := 0 < w.b ∧ 0 < w.c ∧ (0 < w.d → 6 ≤ v w)

theorem start_ok : Sound start := by norm_num [Sound,start,v]

theorem take_ok (a d : ℕ) {b c : ℕ} (hb : 0 < b) (hc : 0 < c) : Sound (take a b c d) := by
  refine ⟨hb,hc,?_⟩
  intro hd
  have ha : 6*c < a := by
    by_contra! h
    have hz : up (256*(a-6*c)) b = 0 := by
      rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero,up,zero_add,Nat.div_eq_of_lt (by omega)]
    simp [take,hz] at hd
  unfold v take;dsimp
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast ha.le

theorem Sound.e {w : Ticket} (hw : Sound w) : Sound (e w) :=
  take_ok _ _ hw.1 (Nat.mul_pos (by decide) hw.2.1)
theorem Sound.f {w : Ticket} (hw : Sound w) : Sound (f w) :=
  take_ok _ _ (Nat.mul_pos (by decide) hw.1) (Nat.mul_pos (by decide) hw.2.1)

theorem fee_nn (w : Ticket) : 0 ≤ fee w := by unfold fee;positivity
theorem pot_nn (w : Ticket) : 0 ≤ pot w := mul_nonneg (fee_nn _) (life_nn _)
theorem fee_e (w : Ticket) : fee (e w) ≤ fee w := by
  unfold fee e take;dsimp;gcongr;exact min_le_left _ _
theorem fee_f (w : Ticket) : fee (f w) ≤ fee w := by
  unfold fee f take;dsimp;gcongr;exact min_le_left _ _

theorem val_e (w : Ticket) : v (e w) = v w/2 ∧ g (e w) = g w/2 := by
  simp only [v,g,e,take,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> rw [div_div,mul_comm]

theorem val_f {w : Ticket} (hw : Sound w) :
    v (f w) = grow (v w) ∧ g (f w) = 3073*g w/2048 := by
  have hc : 0 < (w.c:ℝ) := by exact_mod_cast hw.2.1
  simp only [v,g,f,take,grow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  constructor <;> field_simp

/-- Any still feasible real delta lies below the rounded cap. -/
theorem fee_of_take {a b c d : ℕ} {r : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hd : r ≤ d/256) (hr : 6 ≤ v (take a b c d) - g (take a b c d)*r) :
    r ≤ fee (take a b c d) := by
  simp only [v,g,take] at hr
  have h0 : (0:ℝ) < c := by exact_mod_cast hc
  have h1 : (0:ℝ) < b := by exact_mod_cast hb
  field_simp at hr
  simp only [fee,take,Nat.cast_min]
  rw [le_div_iff₀ (by norm_num),le_min_iff]
  refine ⟨(le_div_iff₀ (by norm_num : (0:ℝ) < 256)).mp hd,?_⟩
  have h2 : 256*(a:ℝ) ≤ b*↑(up (256*(a-6*c)) b) + 256*(6*c) := by
    exact_mod_cast (show 256*a ≤ b*up (256*(a-6*c)) b + 256*(6*c) from by
      have := up_ge (256*(a-6*c)) hb; omega)
  apply le_of_mul_le_mul_left _ h1
  linarith only [h2,hr]

end
end Coverage.Pay
