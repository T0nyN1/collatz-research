import Coverage.Slope
namespace Coverage.Pay
open Collatz InverseBudget

def width (u v : ℕ) := u-v+(v-u)

def Match (B t k s h : ℕ) :=
  (t=s ∧ k=h) ∨ Later B t k s h ∨ Later B s h t k

theorem separation_of (D : type_of% @Sep.measure) (H : type_of% @high_decay) :
    ∀ {B t x s a : ℕ}, 8 ≤ B → 0<x → 0<a → HighAt (21*B) t x → HighAt (21*B) s a →
    OddSimple t x → OddSimple s a → orbit T t x = orbit T s a →
    Near B x a → Near B a x → Match B t (odds t x) s (odds s a) := by
  intro B t x s a hB hx ha h1 h2 h3 h4 he h5 h6
  have h : |Sep.delta t (odds t x)-Sep.delta s (odds s a)| ≤ 44/2^B := by
    exact abs_sub_le_iff.mpr ⟨delta_le H (by omega) hx ha h1 h3 he h5,
      delta_le H (by omega) ha hx h2 h4 he.symm h6⟩
  rcases le_total s t with ht|ht
  · exact (slope D hB ht h).imp_right Or.inl
  rw [abs_sub_comm] at h
  rcases slope D hB ht h with ⟨hu,hv⟩|hv
  · exact Or.inl ⟨hu.symm,hv.symm⟩
  exact Or.inr (Or.inr hv)

/-- A gap in both clocks. Equal clocks are allowed, even for distinct positive starts. -/
theorem separation {B t x s a : ℕ} (hB : 8 ≤ B) (hx : 0<x) (ha : 0<a)
    (h1 : HighAt (21*B) t x) (h2 : HighAt (21*B) s a)
    (h3 : OddSimple t x) (h4 : OddSimple s a) (he : orbit T t x = orbit T s a)
    (h5 : Near B x a) (h6 : Near B a x) :
    Match B t (odds t x) s (odds s a) :=
  separation_of Sep.measure high_decay hB hx ha h1 h2 h3 h4 he h5 h6

theorem gap_size {v d : ℕ} (h : 2^(166+80*d) ≤ 44*(4*v)^80) : 2^d < v := by
  by_contra! h'
  have hz := h.trans (Nat.mul_le_mul_left 44 (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left 4 h') 80))
  rw [mul_pow,pow_add,mul_comm 80 d,pow_mul,←mul_assoc] at hz
  have ht : (2:ℕ)^166 ≤ 44*4^80 := Nat.le_of_mul_le_mul_right hz (by positivity)
  norm_num at ht

theorem clock_window_of (S : type_of% @separation) :
    ∀ {d t x s a : ℕ}, 0<x → 0<a →
      HighAt (21*(166+80*d)) t x → HighAt (21*(166+80*d)) s a →
      OddSimple t x → OddSimple s a → orbit T t x = orbit T s a →
      Near (166+80*d) x a → Near (166+80*d) a x →
      (width (odds t x) (odds s a) ≤ 2^d ∨ width t s ≤ 2^d) →
      t=s ∧ odds t x=odds s a := by
  intro d t x s a hx ha h1 h2 h3 h4 he h5 h6 h7
  rcases S (by omega) hx ha h1 h2 h3 h4 he h5 h6 with h|⟨_,hl,_,hu⟩|⟨_,hl,_,hu⟩
  · exact h
  · have := gap_size hu
    unfold width at h7;omega
  · have := gap_size hu
    unfold width at h7;omega

theorem clock_window {d t x s a : ℕ} (hx : 0<x) (ha : 0<a)
    (h1 : HighAt (21*(166+80*d)) t x) (h2 : HighAt (21*(166+80*d)) s a)
    (h3 : OddSimple t x) (h4 : OddSimple s a) (he : orbit T t x = orbit T s a)
    (h5 : Near (166+80*d) x a) (h6 : Near (166+80*d) a x)
    (h7 : width (odds t x) (odds s a) ≤ 2^d ∨ width t s ≤ 2^d) :
    t=s ∧ odds t x=odds s a :=
  clock_window_of separation hx ha h1 h2 h3 h4 he h5 h6 h7
end Coverage.Pay
