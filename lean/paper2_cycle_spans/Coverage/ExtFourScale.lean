import Coverage.ThirdLeast

namespace Coverage.RayAttack.Large.Wide
open Coverage.Direct Finset
set_option autoImplicit false
noncomputable section


structure Segment (x N : ℕ) (y : ℕ → ℕ) : Prop where
  odd : ∀ i≤N, y i%2=1
  band : ∀ i≤N, x≤y i ∧ y i<4*x
  short : ∀ i<N, ShortOdd (y i) (y (i+1))

def bit (x u : ℕ) : ℕ := if u<2*x then 2 else 1
def scaled (x u : ℕ) : ℕ := if u<2*x then 2*u else u
def gap (x u v : ℕ) : ℕ :=
  if 3*scaled x u+bit x u=2*scaled x v then 1 else 2

theorem bit_le (x u : ℕ) : bit x u≤2 := by unfold bit;split<;>omega

theorem scaled_bound {x u : ℕ} (hu : x≤u ∧ u<4*x) :
    2*x≤scaled x u ∧ scaled x u<2*(2*x) := by
  unfold scaled;split<;>omega

theorem scaled_inj {x u v : ℕ} (hu : u%2=1) (hv : v%2=1)
    (he : scaled x u=scaled x v) : u=v := by
  unfold scaled at he;split_ifs at he<;>omega

theorem same_parity {x u v : ℕ} (hu : u%2=1) (hv : v%2=1)
    (ha : bit x u=bit x v) : 2∣scaled x v-scaled x u := by
  apply Nat.dvd_of_mod_eq_zero
  unfold bit at ha
  unfold scaled
  split_ifs at ha ⊢ <;> omega

theorem motion {x u v : ℕ} (hu : x≤u ∧ u<4*x) (hv : x≤v ∧ v<4*x)
    (hs : ShortOdd u v) :
    2^gap x u v*scaled x v=3*scaled x u+bit x u ∧
    (gap x u v=1 → bit x u≤bit x v) ∧ (gap x u v≠1 → bit x v≤bit x u) := by
  unfold ShortOdd at hs
  unfold gap bit scaled
  split_ifs <;> norm_num <;> omega

def clock (x : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => clock x y i k + gap x (y (i+k)) (y (i+k+1))

def lift (x : ℕ) (y : ℕ → ℕ) (i k : ℕ) :=
  2^clock x y i k * scaled x (y (i+k))

def score (x : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => score x y i k + clock x y i (k+1)

variable {x N i j k : ℕ} {y : ℕ → ℕ}

theorem step (H : Segment x N y) (hi : i+k<N) :
    lift x y i (k+1)=3*lift x y i k+2^clock x y i k*bit x (y (i+k)) := by
  have h := (motion (H.band (i+k) hi.le) (H.band (i+k+1) hi) (H.short _ hi)).1
  rw [lift,lift,clock,←Nat.add_assoc i,pow_add,mul_assoc,h]
  ring

theorem scale_le {x u v a b : ℕ} (hu : x≤u ∧ u<2*x) (hv : x≤v ∧ v<2*x)
    (h : 2^a*u<2^b*v) : a≤b := by
  by_contra! hn
  have hs : b+1≤a := hn
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hs) hu.1
  rw [pow_succ,mul_assoc] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_left hv.2 (by positivity : 0<2^b)
  exact h.not_ge (h₂.le.trans h₁)

theorem grid {u v a b : ℕ} (he : a≤b) (hl : 2^a*u<2^b*v) :
    2^a*u+2^a≤2^b*v := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add,mul_assoc] at hl ⊢
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (show u+1≤2^r*v from Nat.lt_of_mul_lt_mul_left hl)

/-- The two possible additive constants are small enough for the order
of strict lifts to persist. -/
theorem order (H : Segment x N y) (hi : i+k≤N) (hj : j+k≤N)
    (hw : scaled x (y i)<scaled x (y j)) :
    lift x y i k<lift x y j k ∧ lift x y j k<2*lift x y i k ∧
    clock x y i k≤clock x y j k ∧ clock x y j k≤clock x y i k+1 := by
  induction k with
  | zero =>
    have hu := scaled_bound (H.band i hi)
    have hv := scaled_bound (H.band j hj)
    simp only [lift,clock,Nat.add_zero,pow_zero,one_mul]
    omega
  | succ k ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih (by omega) (by omega)
    have h₀ : lift x y i k+2^clock x y i k≤lift x y j k := grid hc ha
    have h₁ : lift x y j k+2^clock x y j k≤2*lift x y i k := by
      have ht : lift x y j k<2^(clock x y i k+1)*scaled x (y (i+k)) := by
        simpa only [lift,pow_succ',mul_assoc] using hb
      simpa only [lift,pow_succ',mul_assoc] using grid hd ht
    have h₂ := Nat.mul_le_mul_left (2^clock x y i k) (bit_le x (y (i+k)))
    have h₃ := Nat.mul_le_mul_left (2^clock x y j k) (bit_le x (y (j+k)))
    have h₄ : 0<2^clock x y i k := by positivity
    have h₅ : 0<2^clock x y j k := by positivity
    have hl : lift x y i (k+1)<lift x y j (k+1) := by
      rw [step H (by omega : i+k<N),step H (by omega : j+k<N)]
      omega
    have hr : lift x y j (k+1)<2*lift x y i (k+1) := by
      rw [step H (by omega : i+k<N),step H (by omega : j+k<N)]
      omega
    have hu := scaled_bound (H.band _ hi)
    have hv := scaled_bound (H.band _ hj)
    refine ⟨hl,hr,scale_le hu hv hl,?_⟩
    apply scale_le hv hu
    simpa only [lift,pow_succ',mul_assoc] using hr

theorem score_band (H : Segment x N y) (hi : i+k≤N) (hj : j+k≤N)
    (hw : scaled x (y i)<scaled x (y j)) :
    score x y i k≤score x y j k ∧ score x y j k≤score x y i k+k := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    have hu := ih (by omega) (by omega)
    have hv := (order H hi hj hw).2.2
    rw [score,score]
    omega


/-- For a fixed gap word, the first count bounds ranks ending with bit 2;
the second bounds all ranks. The empty gap word still has one input bit. -/
def counts (x : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,2)
  | k+1 =>
    let c := counts x y i k
    if gap x (y (i+k)) (y (i+k+1))=1 then (c.2,c.2+(c.2-c.1)) else (c.1,c.2+c.1)

def rank (x : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => if bit x (y i)=2 then 0 else 1
  | k+1 =>
    if bit x (y (i+k+1))=2 then rank x y i k else
      (if gap x (y (i+k)) (y (i+k+1))=1 then (counts x y i k).2-(counts x y i k).1
       else (counts x y i k).1)+rank x y i k

theorem ordered (x : ℕ) (y : ℕ → ℕ) (i k : ℕ) :
    (counts x y i k).1≤(counts x y i k).2 := by
  cases k with
  | zero => simp [counts]
  | succ k => rw [counts];split <;> simp

theorem rank_state (H : Segment x N y) (hi : i+k≤N) :
    rank x y i k < (counts x y i k).2 ∧
    (rank x y i k < (counts x y i k).1 ↔ bit x (y (i+k))=2) := by
  induction k with
  | zero =>
    rw [rank,counts,Nat.add_zero]
    split <;> simp_all
  | succ k ih =>
    obtain ⟨hl,hh⟩ := ih (by omega)
    obtain ⟨_,ha,hb⟩ := motion (H.band (i+k) (by omega)) (H.band (i+k+1) (by omega))
      (H.short _ (by omega))
    rw [rank,counts,←Nat.add_assoc i]
    have hc := bit_le x (y (i+k))
    have hd := bit_le x (y (i+k+1))
    have he := ordered x y i k
    split_ifs <;> dsimp only <;> omega

theorem bit_equal (H : Segment x N y) (hi : i+k≤N) (hj : j+k≤N)
    (hc : counts x y i k=counts x y j k) (hr : rank x y i k=rank x y j k) :
    bit x (y (i+k))=bit x (y (j+k)) := by
  have hu := (rank_state H hi).2
  have hv := (rank_state H hj).2
  rw [hr,hc] at hu
  unfold bit at hu hv ⊢
  split_ifs at hu hv ⊢ <;> omega

theorem factor {a b c d v r : ℕ}
    (ha : 2^r*b=3*a+v) (hc : 2^r*d=3*c+v) (ht : 3^k ∣ c-a) :
    3^(k+1)∣d-b := by
  have hcop := ((by decide : Nat.Coprime 3 2).pow_left (k+1)).pow_right r
  apply hcop.dvd_of_dvd_mul_left
  rw [Nat.mul_sub,ha,hc,show 3*c+v-(3*a+v)=3*(c-a) by omega,pow_succ']
  exact Nat.mul_dvd_mul_left _ ht

/-- Same score fixes every prefix clock and hence both counts. With
the same rank the additive bits are forced as well. -/
theorem decode (H : Segment x N y) (hi : i+k≤N) (hj : j+k≤N)
    (hw : scaled x (y i)<scaled x (y j))
    (hs : score x y i k=score x y j k) :
    clock x y i k=clock x y j k ∧ counts x y i k=counts x y j k ∧
    (rank x y i k=rank x y j k → 3^k ∣ scaled x (y (j+k))-scaled x (y (i+k))) := by
  induction k with
  | zero => simp [clock,counts]
  | succ k ih =>
    have hi' : i+k≤N := by omega
    have hj' : j+k≤N := by omega
    have hu := (order H hi hj hw).2.2.1
    have hv := (score_band H hi' hj' hw).1
    rw [score,score] at hs
    have hs' : score x y i k=score x y j k := by omega
    have hclock : clock x y i (k+1)=clock x y j (k+1) := by omega
    obtain ⟨ha,hb,hd⟩ := ih hi' hj' hs'
    have hgap : gap x (y (i+k)) (y (i+k+1)) = gap x (y (j+k)) (y (j+k+1)) := by
      rw [clock,clock,ha] at hclock
      omega
    have hcount : counts x y i (k+1)=counts x y j (k+1) := by
      rw [counts,counts,hgap,hb]
    refine ⟨hclock,hcount,?_⟩
    intro hr
    have hbit := bit_equal H hi hj hcount hr
    rw [←Nat.add_assoc,←Nat.add_assoc] at hbit
    have hprev : rank x y i k=rank x y j k := by
      rw [rank,rank,hbit,hb,hgap] at hr
      split_ifs at hr <;> omega
    have he := bit_equal H hi' hj' hb hprev
    have h₁ := (motion (H.band (i+k) hi') (H.band (i+k+1) (by omega))
        (H.short _ (by omega))).1
    have h₂ := (motion (H.band (j+k) hj') (H.band (j+k+1) (by omega))
        (H.short _ (by omega))).1
    rw [hgap,he] at h₁
    exact factor h₁ h₂ (hd hprev)

theorem unique (H : Segment x N y) (hi : i+k≤N) (hj : j+k≤N)
    (hw : scaled x (y i)<scaled x (y j)) (hx : x≤3^k)
    (hs : score x y i k=score x y j k) (hr : rank x y i k=rank x y j k) :
    False := by
  obtain ⟨ha,hb,hd⟩ := decode H hi hj hw hs
  have ht := (order H hi hj hw).1
  rw [lift,lift,ha] at ht
  have hm := Nat.lt_of_mul_lt_mul_left ht
  have hp := same_parity (H.odd _ hi) (H.odd _ hj) (bit_equal H hi hj hb hr)
  have hu := ((by decide : Nat.Coprime 2 3).pow_right k).mul_dvd_of_dvd_of_dvd hp (hd hr)
  have hv := Nat.le_of_dvd (by omega) hu
  have hl := scaled_bound (H.band _ hi)
  have hh := scaled_bound (H.band _ hj)
  omega

theorem collision_of {L : ℕ} (H : Segment x N y) (hk : k+(k+1)*L≤N) (hx : x≤3^k)
    (hcount : ∀ i, i+k≤N → (counts x y i k).2≤L) :
    ∃ i j, i<j ∧ j≤(k+1)*L ∧ y i=y j := by
  by_contra! hn
  let s := range ((k+1)*L+1)
  have hs (i : ℕ) (hi : i∈s) : i≤(k+1)*L := Nat.le_of_lt_succ (mem_range.mp hi)
  have vw (i : ℕ) (hi : i∈s) : i+k≤N := by have := hs _ hi;omega
  have inj {i j : ℕ} (hi : i∈s) (hj : j∈s)
      (he : scaled x (y i)=scaled x (y j)) : i=j := by
    have hu := scaled_inj (H.odd _ (by have := vw _ hi;omega : i≤N))
      (H.odd _ (by have := vw _ hj;omega : j≤N)) he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact False.elim (hn i j hl (hs _ hj) hu)
    · exact hl
    · exact False.elim (hn j i hl (hs _ hi) hu.symm)
  obtain ⟨a,ha,hm⟩ := exists_min_image s (fun i => scaled x (y i))
      ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  let m := score x y a k
  let f (i : ℕ) := (score x y i k, rank x y i k)
  have hmap : Set.MapsTo f ↑s ↑((Icc m (m+k)) ×ˢ (range L)) := by
    intro i hi
    refine mem_product.mpr ⟨mem_Icc.mpr ?_,mem_range.mpr ?_⟩
    · rcases (hm i hi).eq_or_lt with he|hl
      · rw [←inj ha hi he]
        exact ⟨le_rfl,Nat.le_add_right _ _⟩
      · exact score_band H (vw _ ha) (vw _ hi) hl
    · exact (rank_state H (vw _ hi)).1.trans_le (hcount i (vw _ hi))
  have hc : ((Icc m (m+k)) ×ˢ (range L)).card<s.card := by
    rw [card_product,Nat.card_Icc,card_range]
    unfold s
    rw [card_range,show m+k+1-m=k+1 by omega]
    exact Nat.lt_succ_self _
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hmap
  have hu : score x y i k=score x y j k := congrArg Prod.fst he
  have hv : rank x y i k=rank x y j k := congrArg Prod.snd he
  rcases lt_trichotomy (scaled x (y i)) (scaled x (y j)) with hl|hl|hl
  · exact unique H (vw _ hi) (vw _ hj) hl hx hu hv
  · exact hne (inj hi hj hl)
  · exact unique H (vw _ hj) (vw _ hi) hl hx hu.symm hv.symm

theorem start (H : Segment x N y) (ht : i<j) (hj : j≤N) (he : y i=y j) :
    y 0=y (j-i) := by
  induction i generalizing j with
  | zero => simpa using he
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have ha := H.short i (by omega)
      rw [he] at ha
      rw [show j+1-(i+1)=j-i by omega]
      exact ih (by omega : i<j) (by omega) (third_back ha (H.short j (by omega)))


/-- Under either orientation of the monotone step the total count is
bounded by twice (13/8)^k. -/
theorem growth (x : ℕ) (y : ℕ → ℕ) (i k : ℕ) :
    8^k*(counts x y i k).2≤2*13^k ∧
    4*8^k*(counts x y i k).1≤5*13^k ∧
    4*8^k*((counts x y i k).2-(counts x y i k).1)≤5*13^k := by
  induction k with
  | zero => simp [counts]
  | succ k ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    have hp : 0≤13^k := Nat.zero_le _
    rw [counts,pow_succ 8,pow_succ 13]
    split
    · dsimp only
      rw [Nat.add_sub_cancel_left]
      constructor
      · linarith only [ha,hc]
      exact ⟨by linarith only [ha,hp],by linarith only [hc,hp]⟩
    · dsimp only
      rw [Nat.add_sub_cancel]
      constructor
      · linarith only [ha,hb]
      exact ⟨by linarith only [hb,hp],by linarith only [ha,hp]⟩

theorem cover (m : ℕ) : ∃ k : ℕ, m+1≤3^k ∧ 3^k≤3*(m+1) := by
  induction m with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨k,ha,hb⟩ := ih
    by_cases h : m+1+1≤3^k
    · exact ⟨k,h,by omega⟩
    · exact ⟨k+1,by rw [pow_succ'];omega,by rw [pow_succ'];omega⟩

end
end Coverage.RayAttack.Large.Wide

