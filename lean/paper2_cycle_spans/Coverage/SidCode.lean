import Coverage.SidPack
import Coverage.SidDiv
import Coverage.SidPeak
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
def sidWord (p q k : ℕ) (a : ℕ → ℤ) (i : Fin k) (j : ℕ) : ℤ :=
  arcShift q i.val a (sidBack p q (j+1))

theorem sid_small_dvd {N : ℕ} {u : ℤ} {X : ℝ} (hd : (3:ℤ)^N ∣ u)
    (hs : (u:ℝ) < 2*X) (ht : 0 < (u:ℝ)+2*X) (hm : 2*X ≤ 3^N) : u=0 := by
  rcases lt_trichotomy 0 u with h|h|h
  · have he : (3:ℝ)^N ≤ (u:ℝ) := by exact_mod_cast Int.le_of_dvd h hd
    linarith only [hs,he,hm]
  · exact h.symm
  have he : (3:ℝ)^N ≤ -(u:ℝ) := by
    exact_mod_cast Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr hd)
  linarith only [ht,he,hm]

theorem sid_unique (C : type_of% @sid_column) (J : type_of% @sid_sum)
    (D : type_of% @sid_div) (P : type_of% @sid_peak)
    {p q k t : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : SidData p q k y a)
    (hk : k ≤ q) (hl : 0 < Sep.delta p q) (ht : 8*(q:ℝ) ≤ 3^(3*t+1)*Sep.delta p q) :
    SidUnique t (sidWord p q k a) := by
  have := b.size
  obtain ⟨X,hx,hmax⟩ := P b d
  have hm : 2*X ≤ 3^(3*t) := by
    rw [pow_succ] at ht
    apply le_of_mul_le_mul_left _ hl
    linarith only [ht,hx]
  have height (j : Fin k) : 0 < (arcShift q j.val y (q-1):ℝ) ∧
      (arcShift q j.val y (q-1):ℝ) ≤ X := by
    have hj : j.val ≤ q-1 := by omega
    rw [arcShift,arcSc,ite_eq_left hj,one_mul,arcAt,ite_eq_left hj]
    have h := hmax (q-1-j.val) (by omega)
    exact ⟨by exact_mod_cast h.1,h.2⟩
  intro i j m n hij eq
  let u := fun (f : ℕ → ℤ) (r : ℕ) =>
    (arcShift q i.val f r + arcShift q n.val f r)-(arcShift q m.val f r + arcShift q j.val f r)
  have rule : ArcRule p q (u y) (u a) := by
    intro r hr
    simp only [u,mul_sub,mul_add,(C b d hk i.isLt).rule r hr,(C b d hk n.isLt).rule r hr,
      (C b d hk m.isLt).rule r hr,(C b d hk j.isLt).rule r hr]
    ring
  have hz (w) (hw : w < 3*t) : u a (sidBack p q (0+w+1)) = 0 := by
    have h := eq w hw
    simp only [sidWord] at h
    simp only [u,zero_add]
    omega
  have hd := D b rule (3*t) 0 hz
  rw [sidBack] at hd
  have hs : u y (q-1) = 0 := by
    apply sid_small_dvd hd _ _ hm
    all_goals
      simp only [u,Int.cast_sub,Int.cast_add]
      linarith only [(height i).1,(height i).2,(height j).1,(height j).2,
        (height m).1,(height m).2,(height n).1,(height n).2]
  rcases J b d hk i.isLt n.isLt m.isLt j.isLt (show q-1 < q by omega)
      (sub_eq_zero.mp hs) with h|h
  · exact ⟨Fin.ext h.1,Fin.ext h.2.symm⟩
  exact (hij (Fin.ext h.1)).elim

theorem sid_code_of (C : type_of% @sid_column) (J : type_of% @sid_sum)
    (D : type_of% @sid_div) (P : type_of% @sid_peak)
    (S : type_of% @sid_select) (K : type_of% @sid_pack)
    {p q k t : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : SidData p q k y a)
    (hk : k ≤ q) (hl : 0 < Sep.delta p q) (ht : 8*(q:ℝ) ≤ 3^(3*t+1)*Sep.delta p q) :
    k ≤ 2*3^t := by
  obtain ⟨s,u,w⟩ := S b t
  apply K w (sid_unique C J D P b d hk hl ht)
  · intro i r
    obtain ⟨h₁,h₂,_⟩ := (C b d hk i.isLt).bit _ (sid_back_lt b (r+1))
    exact ⟨h₁,h₂⟩
  intro i r hr
  obtain ⟨h₀,hh⟩ := w.hot r hr
  obtain ⟨h₁,h₂⟩ := sid_back_step b r
  have h := (C b d hk i.isLt).step _ (sid_back_lt b (r+1)) (h₂.mpr hh)
  rw [h₁] at h
  unfold sidWord
  rwa [Nat.sub_add_cancel h₀]

theorem sid_code {p q k t : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : SidData p q k y a)
    (hk : k ≤ q) (hl : 0 < Sep.delta p q) (ht : 8*(q:ℝ) ≤ 3^(3*t+1)*Sep.delta p q) :
    k ≤ 2*3^t :=
  sid_code_of sid_column sid_sum sid_div sid_peak sid_select sid_pack b d hk hl ht
end
end Coverage.Direct
