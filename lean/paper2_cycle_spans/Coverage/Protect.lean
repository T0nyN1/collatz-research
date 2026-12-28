import Coverage.Residents
namespace Coverage.Guard
open Collatz InverseBudget InverseOpt FirstMerge Finset Ray

def Secure (L x : ℕ) := ∀ j ≤ L, ∀ a s, F s a=F j x →
  (a=x ∧ s=j) ∨ 20*speed s a < 17*speed j x

def Protected (L J q : ℕ) :=
  span J q ∧ 3∣start L q ∧ ∀ j ≤ L, odds j (start L q)=j ∧
    ∀ a s, F s a=F j (start L q) → (a=start L q ∧ s=j) ∨
      cap L J ≤ a ∧ 20*speed s a < 17*speed j (start L q)

theorem climb {x w t : ℕ} (hx : x+1=2^t*w) :
    F t x+1=3^t*w ∧ odds t x=t := by
  induction t generalizing w x with
  | zero => simpa [F,odds] using hx
  | succ t ih =>
    rw [pow_succ',mul_assoc] at hx
    have ho : x%2=1 := by omega
    have he : T x+1=2^t*(3*w) := by
      rw [mul_left_comm (2^t)]
      norm_num [T,ho]
      omega
    obtain ⟨h,h'⟩ := ih he
    rw [odds_first,h',ho]
    change orbit T (t+1) x+1=_ ∧ _
    rw [orbit_succ]
    exact ⟨by rw [show orbit T t (T x) + 1 = _ from h,pow_succ];ring,rfl⟩

theorem ascent_prefix {L j q : ℕ} (hq : 0<q) (hj : j≤L) :
    odds j (start L q)=j :=
  (climb (w:=2^(L-j)*q) (x:=start L q) (t:=j) (by
    rw [start_eq _ hq,←mul_assoc,←pow_add,Nat.add_sub_of_le hj])).2

theorem ascent_end {L q : ℕ} (hq : 0<q) : F L (start L q)=finish L q := by
  have hh := (climb (start_eq L hq)).1
  have he := finish_eq L hq
  omega

theorem margin {L J q j a s : ℕ} (hL : 0<L) (hq : span J q)
    (hj : j ≤ L) (ha : cap L J ≤ a) (he : F s a=F j (start L q)) :
    20*speed s a < 17*speed j (start L q) := by
  let x := start L q
  let A := amp L J
  have hh : (x:ℚ)+1 < 17*(A:ℚ) := by
    exact_mod_cast (start_eq L (span_pos hq)).trans_lt (entry_high hq)
  have hg : (20:ℚ)*A≤a := by exact_mod_cast ha
  have hy : speed s a * a ≤ (F s a:ℚ) := by
    rw [speed,G,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (F s a:ℚ)]
    exact_mod_cast base_growth s a
  have hz : (F j x:ℚ)+1 ≤ speed j x * (x+1:ℚ) := by
    rw [speed,G,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    have hjx : odds j x=j := ascent_prefix (span_pos hq) hj
    have ho := odd_limit j x
    rw [hjx] at ho ⊢
    exact_mod_cast ho
  have hp : 0<(A:ℚ) := by exact_mod_cast (show 0<A from lt_of_lt_of_le (by decide) (amp_ge J hL))
  rw [he] at hy
  apply lt_of_mul_lt_mul_right _ hp.le
  change _ < 17*speed j x*A
  change speed s a*a ≤ (F j x:ℚ) at hy
  linarith only [hy,hz,mul_lt_mul_of_pos_left hh (speed_pos j x),
    mul_le_mul_of_nonneg_left hg (speed_pos s a).le]

theorem protect_one {L J q : ℕ} (hL : 0<L) (hq : span J q) (hm : 3∣start L q)
    (hc : ¬Rival L J q) : Protected L J q := by
  refine ⟨hq,hm,?_⟩
  intro j hj
  have hp := span_pos hq
  refine ⟨ascent_prefix hp hj,?_⟩
  intro a s he
  by_cases ha : cap L J≤a
  · exact Or.inr ⟨ha,margin hL hq hj ha he⟩
  left
  by_contra hn
  have hf := follow he (L-j)
  rw [Nat.add_sub_of_le hj,ascent_end hp] at hf
  exact hc ⟨a,lt_of_not_ge ha,s+(L-j),hf,fun h => hn ⟨h.1,by have := h.2;omega⟩⟩

theorem protect_of (S : type_of% @short_loss) (H : type_of% @late_scale)
    (C : type_of% @competitor) :
    ∀ {L b : ℕ}, 0<L → 16*(L+15)≤b →
      ∃ R : Finset ℕ, 3^(5*b) ≤ 54*R.card ∧ ∀ q ∈ R, Protected L (5*b) q := by
  intro L b hL hb
  obtain ⟨R,hr,hs⟩ := survivors S H C hL hb
  refine ⟨R,hr,?_⟩
  intro q hq
  obtain ⟨hv,hm,hc⟩ := hs q hq
  exact protect_one hL hv hm hc

theorem protect {L b : ℕ} (hL : 0<L) (hb : 16*(L+15)≤b) :
    ∃ R : Finset ℕ, 3^(5*b) ≤ 54*R.card ∧ ∀ q ∈ R, Protected L (5*b) q :=
  protect_of short_loss late_scale competitor hL hb

end Coverage.Guard
