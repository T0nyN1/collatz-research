import Coverage.ThirdLeast

namespace Coverage.RayAttack.ShortWindows
open Coverage.Direct Finset
set_option autoImplicit false
noncomputable section


/-- Each new short gap contributes its bit at the low end. -/
def code (y : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => if 3*y (i+h)+1=2*y (i+h+1) then 2*code y i h else 2*code y i h+1

theorem small (y : ℕ → ℕ) (i h : ℕ) : code y i h < 2^h := by
  induction h with
  | zero => simp [code]
  | succ h ih =>
    rw [code,pow_succ']
    split <;> omega

theorem cut {y : ℕ → ℕ} {i j h : ℕ} (he : code y i (h+1) = code y j (h+1))
    (hi : ShortOdd (y (i+h)) (y (i+h+1))) (hj : ShortOdd (y (j+h)) (y (j+h+1))) :
    code y i h=code y j h ∧ ∃ d : ℕ,
       2^d*y (i+h+1)=3*y (i+h)+1 ∧ 2^d*y (j+h+1)=3*y (j+h)+1 := by
  rw [code,code] at he
  split_ifs at he with ha hb hc
  · exact ⟨by omega,1,ha.symm,hb.symm⟩
  · omega
  · omega
  · exact ⟨by omega,2,(hi.resolve_left ha).symm,(hj.resolve_left hc).symm⟩

theorem factor {a b c d k h : ℕ}
    (hx : 2^k*b=3*a+1) (hy : 2^k*d=3*c+1) (ha : 3^h ∣ a-c) :
    3^(h+1) ∣ b-d := by
  have hc := ((by decide : Nat.Coprime 3 2).pow_left (h+1)).pow_right k
  apply hc.dvd_of_dvd_mul_left
  rw [Nat.mul_sub,hx,hy,show 3*a+1-(3*c+1)=3*(a-c) by omega,pow_succ']
  exact Nat.mul_dvd_mul_left _ ha

theorem divisible {N i j h : ℕ} {y : ℕ → ℕ}
    (he : ∀ k<N, ShortOdd (y k) (y (k+1)))
    (hi : i+h≤N) (hj : j+h≤N) (hc : code y i h=code y j h) :
    3^h ∣ y (i+h)-y (j+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    obtain ⟨hu,k,ha,hb⟩ := cut hc (he _ (by omega)) (he _ (by omega))
    exact factor ha hb (ih (by omega) (by omega) hu)

theorem compare {N i j h : ℕ} {y : ℕ → ℕ}
    (he : ∀ k<N, ShortOdd (y k) (y (k+1)))
    (hi : i+h≤N) (hj : j+h≤N) (hc : code y i h=code y j h)
    (ho : y (i+h)%2=1) (hp : y (j+h)%2=1) (hb : y (i+h)<y (j+h)+2*3^h) :
    y (i+h) ≤ y (j+h) := by
  have h₂ : 2∣y (i+h)-y (j+h) := Nat.dvd_of_mod_eq_zero (by omega)
  have h₃ := divisible he hi hj hc
  have hd := ((by decide : Nat.Coprime 2 3).pow_right h).mul_dvd_of_dvd_of_dvd h₂ h₃
  by_contra! hn
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem rewind {N i j h : ℕ} {y : ℕ → ℕ}
    (he : ∀ k<N, ShortOdd (y k) (y (k+1)))
    (hi : i+h≤N) (hj : j+h≤N) (hc : y (i+h)=y (j+h)) : y i=y j := by
  induction h with
  | zero => exact hc
  | succ h ih =>
    have ha := he (i+h) (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc] at hc
    rw [hc] at ha
    exact ih (by omega) (by omega) (third_back ha (he (j+h) (by omega)))

theorem equal {N i j h x : ℕ} {y : ℕ → ℕ}
    (he : ∀ k<N, ShortOdd (y k) (y (k+1)))
    (hi : i+h≤N) (hj : j+h≤N) (hc : code y i h=code y j h)
    (ho : y (i+h)%2=1) (hp : y (j+h)%2=1)
    (hb : x≤y (i+h) ∧ y (i+h)<x+2*3^h) (hd : x≤y (j+h) ∧ y (j+h)<x+2*3^h) :
    y i=y j :=
  rewind he hi hj (Nat.le_antisymm (compare he hi hj hc ho hp (by omega))
    (compare he hj hi hc.symm hp ho (by omega)))



/-- Only the terminal window values need to lie in one narrow interval. -/
theorem trio_return {x h : ℕ} {y : ℕ → ℕ}
    (ho : ∀ i≤2^h, y (i+h)%2=1)
    (hb : ∀ i≤2^h, x≤y (i+h) ∧ y (i+h)<x+2*3^h)
    (he : ∀ i<h+2^h, ShortOdd (y i) (y (i+1))) :
    ∃ q, 0<q ∧ q≤2^h ∧ y 0=y q := by
  have hm : Set.MapsTo (fun i => code y i h) ↑(range (2^h+1)) ↑(range (2^h)) :=
    fun i _ => mem_range.mpr (small y i h)
  have hc : (range (2^h)).card < (range (2^h+1)).card := by simp
  obtain ⟨i,hi,j,hj,hne,hc⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  have hu : i≤2^h := Nat.le_of_lt_succ (mem_range.mp hi)
  have hv : j≤2^h := Nat.le_of_lt_succ (mem_range.mp hj)
  have hd := equal (i:=i) (j:=j) (h:=h) he (by omega) (by omega)
    hc (ho i hu) (ho j hv) (hb i hu) (hb j hv)
  rcases lt_or_gt_of_ne hne with h₁ | h₁
  · refine ⟨j-i,by omega,by omega,rewind (h:=i) he (by omega) (by omega) ?_⟩
    rw [Nat.zero_add,Nat.sub_add_cancel h₁.le]
    exact hd
  · refine ⟨i-j,by omega,by omega,rewind (h:=j) he (by omega) (by omega) ?_⟩
    rw [Nat.zero_add,Nat.sub_add_cancel h₁.le]
    exact hd.symm

theorem trio_repeat {x h : ℕ} {y : ℕ → ℕ} (hh : x≤3^h)
    (ho : ∀ i≤h+2^h, y i%2=1) (hb : ∀ i≤h+2^h, x≤y i ∧ y i<3*x)
    (he : ∀ i<h+2^h, ShortOdd (y i) (y (i+1))) :
    ∃ i j, i<j ∧ j≤h+2^h ∧ y i=y j := by
  obtain ⟨q,hq,ht,hu⟩ := trio_return (x:=x) (h:=h)
    (fun i hi => ho (i+h) (by omega))
    (fun i hi => by have := hb (i+h) (by omega);omega) he
  exact ⟨0,q,hq,by omega,hu⟩

end
end Coverage.RayAttack.ShortWindows
