import Coverage.ThirdHeight
import Coverage.ArcRemove
import Coverage.SidRemove
import Coverage.CrossRemove
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def ThirdNarrow (x p q : ℕ) : Prop :=
  0<p ∧ F p x=x ∧ (∀ t, 0<t → t<p → F t x≠x) ∧ odds p x=q ∧
  10^27<q ∧ q.gcd p=1 ∧ ArcWidePair x p q 16 ∧ ¬ ArcWidePair x p q 0

theorem third_span_of (H : type_of% @third_height) (T0 : type_of% @third_least)
    (C : type_of% @arc_turn) (A : type_of% @arc_remove) (S : type_of% @sid_remove)
    (G : type_of% @cross_remove) {x : ℕ} (hx : LeastBad x) (hb : ThirdBound x) :
    (x%81=28 ∨ x%81=37) ∧ ∃ p q, ThirdNarrow x p q := by
  classical
  obtain ⟨e,hr⟩ := T0 hx hb
  let p := Nat.find e
  obtain ⟨hp,he⟩ : 0<p ∧ F p x=x := Nat.find_spec e
  let q := odds p x
  have hm (t : ℕ) (ht : 0<t) (hl : t<p) : F t x≠x := fun hh => Nat.find_min e hl ⟨ht,hh⟩
  have l : ArcLoop x p q := ⟨hx.1,hp,he,rfl,arc_simple he hm⟩
  obtain ⟨hq,_,hu,_⟩ := C l.bad hp he l.count
  have hh := H hx hb l (by omega)
  have bound {i j : ℕ} (hi : i<p) (hj : j<p) (h₁ : F i x%2=1) (h₂ : F j x%2=1) :
      q*i+p*odds j x<q*j+p*odds i x+p := by
    exact lt_of_not_ge (fun hn => hh ⟨i,hi,j,hj,h₁,h₂,by omega⟩)
  have hs : SidNarrow x p q := by
    intro i hi j hj h₁ h₂
    have := bound hi hj h₁ h₂
    omega
  have hg : ¬ CrossPair x p q := by
    rintro ⟨i,hi,j,hj,h₁,h₂,ht,_⟩
    have := bound hi hj h₁ h₂
    omega
  have stop : ¬∃ j, F j x=1 := by rintro ⟨j,hj⟩; exact hx.1.2 j hj
  refine ⟨hr,p,q,hp,he,hm,rfl,lt_of_not_ge (fun hl => stop (S hx.1.1 hp he hm hs hl)),?_,?_,hh⟩
  · have hk : ¬1<q.gcd p := fun h => stop (G hx.1.1 hp he hm h hg)
    have hd := Nat.gcd_pos_of_pos_left p (show 0<q by omega)
    omega
  exact not_not.mp fun hn => stop (A hx.1.1 hp he hm hn)

theorem third_span {x : ℕ} (hx : LeastBad x) (hb : ThirdBound x) :
    (x%81=28 ∨ x%81=37) ∧ ∃ p q, ThirdNarrow x p q :=
  third_span_of third_height third_least arc_turn arc_remove sid_remove cross_remove hx hb
end
end Coverage.Direct
