import Coverage.LogForm
namespace Coverage.Sep
open Nat Real

theorem reverse_form {n : ℕ} :
    Form (5*n+1) (fun x => raw x^n * (-x)) := by
  have h := (raw_form.pow n).mul (Form.term (d:=1) 1 1 0 le_rfl (by decide))
  simpa [mon] using h

theorem reverse_log (Pr : type_of% @primitive) (B : type_of% @peak)
    {n u v : ℕ} (hn : Odd n) (hu : v < u) (hv : u < 2*v) (hd : delta u v ≤ 0) :
    1 ≤ (lcmUpto (5*n+1):ℝ)*(v*(1/576)^n + 5529600^n*|delta u v|) := by
  obtain ⟨G,C,hC,bC,hG,hE⟩ := Pr (reverse_form (n:=n))
  dsimp only at bC hG
  rw [raw_mass,neg_neg,mul_one] at bC
  let F := fun x => -G x
  have hE' (x : ℝ) (hx : Node x) :
      Cleared (lcmUpto (5*n+1)) (F x - -C*log x) := by
    have ht := (hE _ hx).smul (-1)
    unfold F
    convert ht using 1;push_cast;ring
  have hF (x : ℝ) (hx : 0 < x) : HasDerivAt F (P x^n) x := by
    convert (hG x hx).neg using 1
    rw [raw_eq hx.ne'];field_simp
  apply combine (lcmUpto_pos _) hu hv hE'
  · obtain ⟨x,hx,he⟩ := unit_mvt (a:=2) (b:=3) (f:=fun x => P x^n)
      (by norm_num) (by norm_num) hF
    rw [←he]
    refine ⟨pow_pos (sign_left hx) n,?_⟩
    exact pow_le_pow_left₀ (sign_left hx).le
      ((le_abs_self _).trans (B hx.1.le (by linarith [hx.2]))) _
  · obtain ⟨x,hx,he⟩ := unit_mvt (a:=3) (b:=4) (f:=fun x => P x^n)
      (by norm_num) (by norm_num) hF
    rw [←neg_sub (F 4),←he]
    refine ⟨neg_pos.mpr (hn.pow_neg (sign_right hx)),(neg_le_abs _).trans ?_⟩
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (B (by linarith [hx.1]) hx.2.le) _
  · rw [abs_of_nonpos hd,show -C * delta u v=C * -delta u v by ring]
    exact ⟨mul_nonneg hC (neg_nonneg.mpr hd),mul_le_mul_of_nonneg_right bC (neg_nonneg.mpr hd)⟩

theorem both_of (Pr : type_of% @primitive) (B : type_of% @peak) :
    ∀ {n u v : ℕ}, Odd n → v < u → u < 2*v →
    1 ≤ (lcmUpto (5*n+1):ℝ)*(v*(1/576)^n + 5529600^n*|delta u v|) := by
  intro n u v hn hu hv
  rcases le_total 0 (delta u v) with hd|hd
  · rw [abs_of_nonneg hd]
    apply (log_form_of Pr B hn hu hv hd).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto (by omega)))
  exact reverse_log Pr B hn hu hv hd

theorem both {n u v : ℕ} (hn : Odd n) (hu : v < u) (hv : u < 2*v) :
    1 ≤ (lcmUpto (5*n+1):ℝ)*(v*(1/576)^n + 5529600^n*|delta u v|) :=
  both_of primitive peak hn hu hv
end Coverage.Sep
