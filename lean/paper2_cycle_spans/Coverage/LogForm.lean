import Coverage.Primitive
namespace Coverage.Sep
open Nat
noncomputable section

def delta (u v : ℕ) : ℝ := u * Real.log 2 - v * Real.log 3

theorem combine {u v L : ℕ} {G : ℝ → ℝ} {C R S : ℝ}
    (hL : 0 < L) (hu : v < u) (hv : u < 2*v)
    (he : ∀ x, Node x → Cleared L (G x - C*Real.log x))
    (ha : 0 < G 3 - G 2 ∧ G 3 - G 2 ≤ R)
    (hb : 0 < G 3 - G 4 ∧ G 3 - G 4 ≤ R)
    (hc : 0 ≤ C * delta u v ∧ C * delta u v ≤ S) :
    1 ≤ (L:ℝ)*(v * R + S) := by
  have hl : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)];ring
  let D := (2*(v:ℝ)-u)*(G 3-G 2) + ((u:ℝ)-v)*(G 3-G 4)
  have ha' : (0:ℝ) < 2*v-u := by exact sub_pos.mpr (by exact_mod_cast hv)
  have hb' : (0:ℝ) < u-v := by exact sub_pos.mpr (by exact_mod_cast hu)
  have hD : 0 < D := add_pos (mul_pos ha' ha.1) (mul_pos hb' hb.1)
  have hbD : D ≤ v * R := by
    unfold D
    apply (add_le_add (mul_le_mul_of_nonneg_left ha.2 ha'.le)
      (mul_le_mul_of_nonneg_left hb.2 hb'.le)).trans
    exact le_of_eq (by ring)
  have hi : Cleared L (D + C*delta u v) := by
    have i3 := he 3 (Or.inr (Or.inl rfl))
    have i2 := he 2 (Or.inl rfl)
    have i4 := he 4 (Or.inr (Or.inr rfl))
    have h := ((i3.sub i2).smul (2*(v:ℤ)-u)).add ((i3.sub i4).smul ((u:ℤ)-v))
    rw [hl] at h
    push_cast at h
    convert h using 1
    unfold D delta;ring
  exact (large_of_cleared hL hi (add_pos_of_pos_of_nonneg hD hc.1)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hbD hc.2) (by positivity))

theorem unit_mvt {F f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : b-a=1)
    (h : ∀ x : ℝ, 0 < x → HasDerivAt F (f x) x) :
    ∃ c : ℝ, (a < c ∧ c < b) ∧ f c = F b - F a := by
  obtain ⟨c,hc,hf⟩ := exists_hasDerivAt_eq_slope F f (a:=a) (b:=b) (by linarith)
    (fun x hx => (h _ (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => h _ (ha.trans hx.1))
  exact ⟨c,hc,by simpa only [hb,div_one] using hf⟩

theorem sign_left {x : ℝ} (hx : 2 < x ∧ x < 3) : 0 < P x := by
  have h1 : 0 < x-2 := by linarith [hx.1]
  have h2 : 0 < 3-x := by linarith [hx.2]
  have h3 : x-4 ≠ 0 := by linarith [hx.2]
  have h4 : 0 < x := by linarith [hx.1]
  unfold P; positivity

theorem sign_right {x : ℝ} (hx : 3 < x ∧ x < 4) : P x < 0 := by
  have h1 : 0 < x-2 := by linarith [hx.1]
  have h2 : 0 < x-3 := by linarith [hx.1]
  have h3 : x-4 ≠ 0 := by linarith [hx.2]
  have h4 : 0 < x := by linarith [hx.1]
  rw [show P x= -(8*(x-2)^3*(x-3)^5*(x-4)^2/x^5) by unfold P;ring]
  exact neg_neg_of_pos (by positivity)

theorem log_form_of (Pr : type_of% @primitive) (B : type_of% @peak) :
    ∀ {n u v : ℕ}, Odd n → v < u → u < 2*v → 0 ≤ delta u v →
    1 ≤ (lcmUpto (5*n):ℝ)*(v*(1/576)^n + 5529600^n*delta u v) := by
  intro n u v hn hu hv hd
  obtain ⟨G,C,hC,bC,hG,hE⟩ := Pr (raw_form.pow n)
  dsimp only at bC hG
  rw [raw_mass] at bC
  have hG' (x : ℝ) (hx : 0 < x) : HasDerivAt G (P x ^ n / x) x := by
    rw [← raw_eq hx.ne'];exact hG x hx
  have bd (x : ℝ) (ha : 2 ≤ x) (hb : x ≤ 4) : |P x ^ n / x| ≤ (1/576)^n := by
    rw [abs_div,abs_pow,abs_of_pos (by linarith : 0 < x)]
    exact (div_le_self (by positivity : 0 ≤ |P x|^n) (by linarith : 1 ≤ x)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (B ha hb) n)
  apply combine (lcmUpto_pos _) hu hv hE
  · obtain ⟨x,hx,he⟩ := unit_mvt (a:=2) (b:=3) (f:=fun x => P x^n/x)
      (by norm_num) (by norm_num) hG'
    rw [← he]
    exact ⟨div_pos (pow_pos (sign_left hx) n) (by linarith [hx.1]),
      (le_abs_self _).trans (bd _ hx.1.le (by linarith [hx.2]))⟩
  · obtain ⟨x,hx,he⟩ := unit_mvt (a:=3) (b:=4) (f:=fun x => P x^n/x)
      (by norm_num) (by norm_num) hG'
    rw [← neg_sub (G 4),← he]
    exact ⟨neg_pos.mpr (div_neg_of_neg_of_pos (hn.pow_neg (sign_right hx)) (by linarith [hx.1])),
      (neg_le_abs _).trans (bd _ (by linarith [hx.1]) hx.2.le)⟩
  · exact ⟨mul_nonneg hC hd,mul_le_mul_of_nonneg_right bC hd⟩

theorem log_form {n u v : ℕ} (hn : Odd n) (hu : v < u) (hv : u < 2*v)
    (hd : 0 ≤ delta u v) :
    1 ≤ (lcmUpto (5*n):ℝ)*(v*(1/576)^n + 5529600^n*delta u v) :=
  log_form_of primitive peak hn hu hv hd
end
end Coverage.Sep
