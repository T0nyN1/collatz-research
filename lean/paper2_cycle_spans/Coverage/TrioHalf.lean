import Coverage.ThirdLeast

namespace Coverage.RayAttack.Large.Half
open Coverage.Direct Finset
set_option autoImplicit false
noncomputable section

structure Segment (x N : ℕ) (y e : ℕ → ℕ) : Prop where
  hx : 4≤x
  band : ∀ i≤N, x≤y i ∧ 2*y i≤9*x ∧ y i%2=1
  step : ∀ i<N, 1≤e i ∧ 2^e i*y (i+1)=3*y i+1

def level (x u : ℕ) : ℕ := if u<2*x then 0 else if u<4*x then 1 else 2
def scaled (x u : ℕ) : ℕ := 2^(2-level x u)*u
def gap (x : ℕ) (y e : ℕ → ℕ) (i : ℕ) : ℕ :=
  e i + level x (y (i+1)) - level x (y i)

def clock (x : ℕ) (y e : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => clock x y e i h + gap x y e (i+h)

def score (x : ℕ) (y e : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => score x y e i h + clock x y e i (h+1)

def lift (x : ℕ) (y e : ℕ → ℕ) (i h : ℕ) : ℕ :=
  2^clock x y e i h * scaled x (y (i+h))

theorem scaled_bound {x : ℕ} {u : ℕ} (hu : x≤u ∧ 2*u≤9*x ∧ u%2=1) :
    4*x≤scaled x u ∧ scaled x u<2*(4*x) := by
  unfold scaled level
  split_ifs <;> norm_num <;> omega

theorem scaled_inj {x : ℕ} {u v : ℕ} (hu : u%2=1) (hv : v%2=1)
    (he : scaled x u=scaled x v) : u=v := by
  unfold scaled level at he
  split_ifs at he <;> norm_num at he <;> omega

theorem coeff (x u : ℕ) : 1≤2^(2-level x u) ∧ 2^(2-level x u)≤4 := by
  unfold level
  split_ifs <;> decide

theorem gap_cap {x N i : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i<N) : e i≤3 := by
  by_contra! hf
  have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
    (show 4≤e i by omega)) (H.band (i+1) hi).1
  rw [(H.step i hi).2] at h
  have hu := (H.band i hi.le).2.1
  have hx := H.hx
  omega

set_option maxHeartbeats 900000 in
theorem motion_of (C : type_of% @gap_cap) {x N i : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i<N) :
    (gap x y e i=1 ∨ gap x y e i=2) ∧
    2^gap x y e i * scaled x (y (i+1))=3*scaled x (y i)+2^(2-level x (y i)) := by
  have hx := H.hx
  obtain ⟨hd,hs⟩ := H.step i hi
  have hc := C H hi
  have hu := H.band i hi.le
  have hv := H.band (i+1) hi
  unfold gap scaled level
  generalize e i=n at hd hs hc ⊢
  interval_cases n <;> norm_num at hs <;> split_ifs <;> norm_num <;> omega

theorem motion {x N i : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i<N) :
    (gap x y e i=1 ∨ gap x y e i=2) ∧
    2^gap x y e i * scaled x (y (i+1))=3*scaled x (y i)+2^(2-level x (y i)) :=
  motion_of gap_cap H hi

theorem gap_add_of (M : type_of% @motion) {x N i : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i<N) :
    gap x y e i + level x (y i)=e i+level x (y (i+1)) := by
  have hu := (M H hi).1
  unfold gap at hu ⊢
  omega

theorem gap_add {x N i : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i<N) :
    gap x y e i + level x (y i)=e i+level x (y (i+1)) :=
  gap_add_of motion H hi

theorem scale_le {x u v a b : ℕ} (hu : 4*x≤u ∧ u<2*(4*x)) (hv : 4*x≤v ∧ v<2*(4*x))
    (h : 2^a*u≤2^b*v) : a≤b := by
  by_contra! hn
  have hs : b+1≤a := hn
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hs) hu.1
  rw [pow_succ,mul_assoc] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_left hv.2 (by positivity : 0<2^b)
  exact h₂.not_ge (h₁.trans h)

theorem grid {u v a b : ℕ} (he : a≤b) (hl : 2^a*u<2^b*v) :
    2^a*u+2^a≤2^b*v := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add,mul_assoc] at hl ⊢
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (show u+1≤2^r*v from Nat.lt_of_mul_lt_mul_left hl)

/-- At a tie, the dyadic scales agree and oddness gives the same
unscaled point. At a strict comparison, the grid absorbs 4 - 1. -/
theorem preserve {x : ℕ} {u v a b : ℕ} (hu : x≤u ∧ 2*u≤9*x ∧ u%2=1)
    (hv : x≤v ∧ 2*v≤9*x ∧ v%2=1)
    (hl : 2^a*scaled x u≤2^b*scaled x v) :
    2^a*(3*scaled x u+2^(2-level x u))≤2^b*(3*scaled x v+2^(2-level x v)) := by
  have hm := scale_le (scaled_bound hu) (scaled_bound hv) hl
  rcases hl.eq_or_lt with he|he
  · have hh := scale_le (scaled_bound hv) (scaled_bound hu) he.ge
    have ht : a=b := by omega
    subst b
    have hf := scaled_inj hu.2.2 hv.2.2 (Nat.eq_of_mul_eq_mul_left (by positivity) he)
    rw [hf]
  have hg := grid hm he
  have hs := Nat.pow_le_pow_right (by decide : 0<2) hm
  have h₁ := Nat.mul_le_mul_left (2^a) (coeff x u).2
  have h₂ := Nat.mul_le_mul_left (2^b) (coeff x v).1
  rw [Nat.mul_add,Nat.mul_add,show 2^a*(3*scaled x u)=3*(2^a*scaled x u) by ring,
    show 2^b*(3*scaled x v)=3*(2^b*scaled x v) by ring]
  omega

theorem advance_of (M : type_of% @motion) {x N i h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h<N) :
    lift x y e i (h+1) =
      2^clock x y e i h*(3*scaled x (y (i+h))+2^(2-level x (y (i+h)))) := by
  rw [lift,clock,←Nat.add_assoc,pow_add,mul_assoc,(M H hi).2]

theorem advance {x N i h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h<N) :
    lift x y e i (h+1) =
      2^clock x y e i h*(3*scaled x (y (i+h))+2^(2-level x (y (i+h)))) :=
  advance_of motion H hi

theorem order_of (A : type_of% @advance) (P : type_of% @preserve) {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hw : scaled x (y i)≤scaled x (y j)) :
    lift x y e i h≤lift x y e j h ∧ lift x y e j h≤2*lift x y e i h ∧
    clock x y e i h≤clock x y e j h ∧ clock x y e j h≤clock x y e i h+1 := by
  induction h with
  | zero =>
    have hu := scaled_bound (H.band i hi)
    have hv := scaled_bound (H.band j hj)
    simp only [lift,clock,Nat.add_zero,pow_zero,one_mul]
    omega
  | succ h ih =>
    obtain ⟨ha,hb,_,_⟩ := ih (by omega) (by omega)
    have hu := H.band (i+h) (by omega)
    have hv := H.band (j+h) (by omega)
    have hl : lift x y e i (h+1)≤lift x y e j (h+1) := by
      rw [A H (by omega : i+h<N),A H (by omega : j+h<N)]
      exact P hu hv ha
    have hr : lift x y e j (h+1)≤2*lift x y e i (h+1) := by
      have ht : 2^clock x y e j h*scaled x (y (j+h))≤
          2^(clock x y e i h+1)*scaled x (y (i+h)) := by
        simpa only [lift,pow_succ',mul_assoc] using hb
      rw [A H (by omega : i+h<N),A H (by omega : j+h<N)]
      simpa only [pow_succ',mul_assoc] using P hv hu ht
    have hu' := scaled_bound (H.band _ hi)
    have hv' := scaled_bound (H.band _ hj)
    refine ⟨hl,hr,scale_le hu' hv' hl,?_⟩
    apply scale_le hv' hu'
    simpa only [lift,pow_succ',mul_assoc] using hr

theorem order {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hw : scaled x (y i)≤scaled x (y j)) :
    lift x y e i h≤lift x y e j h ∧ lift x y e j h≤2*lift x y e i h ∧
    clock x y e i h≤clock x y e j h ∧ clock x y e j h≤clock x y e i h+1 :=
  order_of advance preserve H hi hj hw

theorem score_band_of (O : type_of% @order) {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hw : scaled x (y i)≤scaled x (y j)) :
    score x y e i h≤score x y e j h ∧ score x y e j h≤score x y e i h+h := by
  induction h with
  | zero => simp [score]
  | succ h ih =>
    have hu := ih (by omega) (by omega)
    have hv := (O H hi hj hw).2.2
    rw [score,score]
    omega

theorem score_band {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hw : scaled x (y i)≤scaled x (y j)) :
    score x y e i h≤score x y e j h ∧ score x y e j h≤score x y e i h+h :=
  score_band_of order H hi hj hw

theorem score_cap_of (S : type_of% @score_band) {x N h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hh : h≤N) :
    ∃ m, ∀ i, i+h≤N → m≤score x y e i h ∧ score x y e i h≤m+h := by
  let s := range (N-h+1)
  obtain ⟨a,ha,hm⟩ := exists_min_image s (fun i => scaled x (y i))
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have ha' : a<N-h+1 := mem_range.mp ha
  refine ⟨score x y e a h,fun i hi => S H (by omega) hi ?_⟩
  exact hm i (mem_range.mpr (by omega))

theorem score_cap {x N h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hh : h≤N) :
    ∃ m, ∀ i, i+h≤N → m≤score x y e i h ∧ score x y e i h≤m+h :=
  score_cap_of score_band H hh

theorem split_score_of (O : type_of% @order) (S : type_of% @score_band) {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+(h+1)≤N) (hj : j+(h+1)≤N)
    (hs : score x y e i (h+1)=score x y e j (h+1)) :
    score x y e i h=score x y e j h ∧ clock x y e i (h+1)=clock x y e j (h+1) := by
  have hi' : i+h≤N := by omega
  have hj' : j+h≤N := by omega
  rw [score,score] at hs
  rcases Nat.le_total (scaled x (y i)) (scaled x (y j)) with hw|hw
  · have hu := (O H hi hj hw).2.2.1
    have hv := (S H hi' hj' hw).1
    omega
  have hu := (O H hj hi hw).2.2.1
  have hv := (S H hj' hi' hw).1
  omega

theorem split_score {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+(h+1)≤N) (hj : j+(h+1)≤N)
    (hs : score x y e i (h+1)=score x y e j (h+1)) :
    score x y e i h=score x y e j h ∧ clock x y e i (h+1)=clock x y e j (h+1) :=
  split_score_of order score_band H hi hj hs

theorem decode_of (T0 : type_of% @split_score) {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hs : score x y e i h=score x y e j h) :
    ∀ k<h, gap x y e (i+k)=gap x y e (j+k) := by
  induction h with
  | zero => intro k hk;omega
  | succ h ih =>
    obtain ⟨hu,hv⟩ := T0 H hi hj hs
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with ha|ha
    · exact ih (by omega) (by omega) hu k ha
    subst k
    have hc : clock x y e i h=clock x y e j h := by
      cases h with
      | zero => rfl
      | succ h => exact (T0 H (by omega) (by omega) hu).2
    rw [clock,clock,hc] at hv
    omega

theorem decode {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hs : score x y e i h=score x y e j h) :
    ∀ k<h, gap x y e (i+k)=gap x y e (j+k) :=
  decode_of split_score H hi hj hs

/-- Count actual words in this segment, including the empty word. -/
theorem word_count_of (B : type_of% @score_cap) (D : type_of% @decode) {x N h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hh : h≤N) :
    ((range (N-h+1)).image (fun i => fun k : Fin h => gap x y e (i+k.val))).card≤h+1 := by
  classical
  obtain ⟨m,hm⟩ := B H hh
  have rep (n : ℕ) : ∃ i : ℕ, (∃ j, j+h≤N ∧ score x y e j h=m+n) →
      i+h≤N ∧ score x y e i h=m+n := by
    by_cases hn : ∃ j, j+h≤N ∧ score x y e j h=m+n
    · obtain ⟨i,hi⟩ := hn
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h => False.elim (hn h)⟩
  choose f hf using rep
  rw [←card_range (h+1)]
  apply card_le_card_of_surjOn (fun n => fun k : Fin h => gap x y e (f n+k.val))
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  have hi' : i+h≤N := by have := mem_range.mp hi;omega
  obtain ⟨h₁,h₂⟩ := hm i hi'
  let n := score x y e i h-m
  have he : score x y e i h=m+n := by unfold n;omega
  obtain ⟨ha,hb⟩ := hf n ⟨i,hi',he⟩
  refine ⟨n,mem_range.mpr (by omega),?_⟩
  funext k
  exact D H ha hi' (hb.trans he.symm) k.val k.isLt

theorem word_count {x N h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hh : h≤N) :
    ((range (N-h+1)).image (fun i => fun k : Fin h => gap x y e (i+k.val))).card≤h+1 :=
  word_count_of score_cap decode H hh

theorem factor {a b c d k h : ℕ}
    (hx : 2^k*b=3*a+1) (hy : 2^k*d=3*c+1) (ha : 3^h ∣ a-c) :
    3^(h+1) ∣ b-d := by
  have hc := ((by decide : Nat.Coprime 3 2).pow_left (h+1)).pow_right k
  apply hc.dvd_of_dvd_mul_left
  rw [Nat.mul_sub,hx,hy,show 3*a+1-(3*c+1)=3*(a-c) by omega,pow_succ']
  exact Nat.mul_dvd_mul_left _ ha

theorem divisible {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (he : ∀ k<h, e (i+k)=e (j+k)) : 3^h∣y (i+h)-y (j+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hu := (H.step (i+h) (by omega)).2
    have hv := (H.step (j+h) (by omega)).2
    rw [he h (by omega)] at hu
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact factor hu hv (ih (by omega) (by omega) (fun k hk => he k (by omega)))

theorem compare_of (D : type_of% @divisible) {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hw : 7*x<4*3^h) (he : ∀ k<h, e (i+k)=e (j+k)) : y (i+h)≤y (j+h) := by
  have ha := H.band _ hi
  have hb := H.band _ hj
  have h₂ : 2∣y (i+h)-y (j+h) := Nat.dvd_of_mod_eq_zero (by omega)
  have h₃ := D H hi hj he
  have hd := ((by decide : Nat.Coprime 2 3).pow_right h).mul_dvd_of_dvd_of_dvd h₂ h₃
  by_contra! hn
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem compare {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hw : 7*x<4*3^h) (he : ∀ k<h, e (i+k)=e (j+k)) : y (i+h)≤y (j+h) :=
  compare_of divisible H hi hj hw he

theorem equal_strict_of (C : type_of% @compare) {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hw : 7*x<4*3^h) (he : ∀ k<h, e (i+k)=e (j+k)) : y (i+h)=y (j+h) := by
  exact Nat.le_antisymm (C H hi hj hw he) (C H hj hi hw (fun k hk => (he k hk).symm))

theorem equal_strict {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hw : 7*x<4*3^h) (he : ∀ k<h, e (i+k)=e (j+k)) : y (i+h)=y (j+h) :=
  equal_strict_of compare H hi hj hw he

theorem equal {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (hw : 9*x≤4*3^h) (he : ∀ k<h, e (i+k)=e (j+k)) : y (i+h)=y (j+h) :=
  equal_strict H hi hj (by have := H.hx;omega) he

theorem rewind {x N i j h : ℕ} {y e : ℕ → ℕ} (H : Segment x N y e) (hi : i+h≤N) (hj : j+h≤N)
    (he : ∀ k<h, e (i+k)=e (j+k)) (hv : y (i+h)=y (j+h)) : y i=y j := by
  induction h with
  | zero => exact hv
  | succ h ih =>
    have ha := (H.step (i+h) (by omega)).2
    have hb := (H.step (j+h) (by omega)).2
    rw [←Nat.add_assoc,←Nat.add_assoc] at hv
    rw [he h (by omega),hv] at ha
    apply ih (by omega) (by omega) (fun k hk => he k (by omega))
    omega

end
end Coverage.RayAttack.Large.Half


