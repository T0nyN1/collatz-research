import Coverage.ShortLoss
import Coverage.LateScale
namespace Coverage.Guard
open Collatz InverseBudget InverseOpt FirstMerge Finset

def start (L q : ℕ) := 2^L*q-1
def finish (L q : ℕ) := 3^L*q-1

theorem span_pos {J q : ℕ} (hq : span J q) : 0<q :=
  lt_of_lt_of_le (by positivity) hq.1

theorem start_eq {q : ℕ} (L : ℕ) (hq : 0<q) : start L q+1=2^L*q :=
  Nat.sub_add_cancel (by exact Nat.one_le_of_lt (by positivity))

theorem finish_eq {q : ℕ} (L : ℕ) (hq : 0<q) : finish L q+1=3^L*q :=
  Nat.sub_add_cancel (by exact Nat.one_le_of_lt (by positivity))

theorem double {a t : ℕ} (h : 3 ∣ F t a) : a=2^t*F t a := by
  induction t with
  | zero => simp [F]
  | succ t ih =>
    have he : F (t+1) a=T (F t a) := orbit_succ' _ _ _
    rw [he] at h ⊢
    have hj : 3 ∣ F t a ∧ 2*T (F t a)=F t a := by
      unfold T at *
      split at h <;> split <;> omega
    rw [pow_succ,mul_assoc,hj.2]
    exact ih hj.1

theorem no_indirect {L J a i q : ℕ} (hL : 0<L) (hq : span J q)
    (hm : 3∣start L q) (ha : a<cap L J) (he : F i a=start L q) :
    a=start L q ∧ i=0 := by
  cases i with
  | zero => exact ⟨he,rfl⟩
  | succ i =>
    have hh := double (t:=i+1) (a:=a) (he.symm ▸ hm)
    rw [he] at hh
    have h2 : 2≤2^(i+1) := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ i+1 by omega)
    have h3 := Nat.mul_le_mul_right (start L q) h2
    have h4 := start_eq L (span_pos hq)
    have h5 := entry_low (L:=L) hq
    have h6 := amp_ge J hL
    unfold cap at ha
    omega

theorem odd_limit (t a : ℕ) :
    2^odds t a*(F t a+1) ≤ 3^odds t a*(a+1) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (odds_time t a)
  have hh := (squeeze t a (odds t a) d rfl hd).2.1
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^d)
  calc
    _ = scaled t a := by
      rw [scaled,←mul_assoc,mul_comm (2^d),←pow_add,←hd]
    _ ≤ _ := hh
    _ ≤ 3^odds t a*(2^d*a+2^d) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _)
    _ = _ := by ring

theorem need_odds {L J q a t : ℕ} (hL : 0<L) (hq : span J q)
    (ha : a<cap L J) (he : F t a=finish L q) : L≤odds t a := by
  by_contra! hn
  have hg := odd_limit t a
  rw [he,finish_eq L (span_pos hq)] at hg
  let k := odds t a
  have h' : 3*(2^L*q) ≤ 2*(a+1) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show k+1≤L from hn)
    have hs : 3*2^L*3^k ≤ 2*(2^k*3^L) := by
      rw [hd,pow_add,pow_add 3,pow_succ 2,pow_succ 3]
      calc
        _ = (3*2^k*2*3^k)*2^d := by ring
        _ ≤ (3*2^k*2*3^k)*3^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^k)
    calc
      _ = (3*2^L*3^k)*q := by ring
      _ ≤ (2*(2^k*3^L))*q := Nat.mul_le_mul_right _ hs
      _ = 2*(2^k*(3^L*q)) := by ring
      _ ≤ 2*(3^k*(a+1)) := Nat.mul_le_mul_left _ hg
      _ = _ := by ring
  have h1 := entry_low (L:=L) hq
  have h2 := amp_ge J hL
  unfold cap at ha
  omega

theorem last_odd {L t a : ℕ} (hL : 0<L) (ho : L≤odds t a) :
    ∃ i j, i+j=t ∧ F i a%2=1 ∧ odds j (F i a)=L := by
  induction t generalizing a with
  | zero => simp [odds] at ho;omega
  | succ t ih =>
    rw [odds_first] at ho
    by_cases h : L≤odds t (T a)
    · obtain ⟨i,j,ht,he,hh⟩ := ih h
      have heq : F (i+1) a=F i (T a) := orbit_succ _ _ _
      exact ⟨i+1,j,by omega,by rw [heq,he],by rw [heq,hh]⟩
    refine ⟨0,t+1,by omega,?_,?_⟩
    · change a%2=1;omega
    change odds (t+1) a = L
    rw [odds_first];omega

end Coverage.Guard
