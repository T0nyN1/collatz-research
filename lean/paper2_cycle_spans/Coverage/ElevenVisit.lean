import Coverage.ElevenForce
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

def elevenLength (h : ℕ) := 33*(4*(elevenCap h+1)+h)+47

theorem eleven_visit_of (N : type_of% @eleven_next) (D : type_of% @eleven_force)
    (C : type_of% @ring_short_corridor) (A : type_of% @arc_time) (B : type_of% @lift_cheap)
    {x z h M : ℕ} (hx : 196608≤x) (hz : 0<z) (hu : x≤3^(2+13*h))
    (hm : ∀ k<h,3^(2+13*k)<x) (hlen : elevenLength h≤M)
    (hb : ∀ i≤M, 2*arcOdd z i≤9*x)
    (hg : ∀ i, i+11≤M → ∃ k<11, 2<arcLen z (i+k)) : LiftVisit x M (arcOdd z) := by
  classical
  by_contra no
  have H : Segment x M (arcOdd z) (arcLen z) := by
    refine ⟨by omega,?_,?_⟩
    · intro i hi
      have ho := (A hz i).2.1
      refine ⟨?_,hb i hi,ho⟩
      by_contra! h
      exact no ⟨_,by omega,h,i,hi,0,by decide,rfl⟩
    intro i _
    exact (A hz i).2.2
  have hs (i : ℕ) (hi : i+11≤M) : ∃ k : ℕ, k<11 ∧ arcLen z (i+k)=3 := by
    obtain ⟨k,hk,h₁⟩ := hg i hi
    have := (B H no).cap (i+k) (by omega)
    exact ⟨k,hk,by omega⟩
  let K := 4*(elevenCap h+1)+h
  have hK : 33*K+47≤M := hlen
  let P := fun i a => ∃ j, j≤11*i+10 ∧ arcLen z (j+3)=3 ∧ a=arcOdd z (j+4)
  let R := fun a b (_ : Unit) => ElevenEdge a b
  have start : ∃ a, P 0 a := by
    obtain ⟨k,hk,hk'⟩ := hs 3 (by omega)
    exact ⟨_,k,by omega,by rwa [show k+3=3+k by omega],rfl⟩
  have move : ∀ i<3*K+3, ∀ a, P i a → ∃ b c, P (i+1) b ∧ R a b c := by
    rintro i hi _ ⟨j,hj,hv,rfl⟩
    have hex := hs (j+4) (by omega)
    let k := Nat.find hex
    obtain ⟨hk,hk'⟩ : k<11 ∧ arcLen z (j+4+k)=3 := Nat.find_spec hex
    have he : arcLen z (j+1+k+3)=3 := by rwa [show j+1+k+3=j+4+k by omega]
    refine ⟨_,(),⟨j+1+k,by omega,he,rfl⟩,
      N hx hz H no (by omega) hv he (by omega) (by omega) ?_⟩
    intro m hl hm' hf
    apply Nat.find_min hex (show m-(j+1)<k by omega)
    exact ⟨by omega,by rwa [show j+4+(m-(j+1))=m+3 by omega]⟩
  obtain ⟨u,_,h₁,h₂⟩ := ring_take P R start move
  refine D (K:=K) hx hu hm le_rfl u hK ?_ ?_ h₂
  · intro i hi
    obtain ⟨j,hj,hv,he⟩ := h₁ i hi
    rw [he]
    exact (C hz H no j (by omega) hv).1
  intro i hi t ht
  obtain ⟨j,hj,_,he⟩ := h₁ i hi
  rw [he] at ht ⊢
  exact ring_band_floor hz H (j+4) t (by omega)

theorem eleven_visit {x z h M : ℕ} (hx : 196608≤x) (hz : 0<z) (hu : x≤3^(2+13*h))
    (hm : ∀ k<h,3^(2+13*k)<x) (hlen : elevenLength h≤M)
    (hb : ∀ i≤M, 2*arcOdd z i≤9*x)
    (hg : ∀ i, i+11≤M → ∃ k<11, 2<arcLen z (i+k)) : LiftVisit x M (arcOdd z) :=
  eleven_visit_of eleven_next eleven_force ring_short_corridor arc_time lift_cheap
    hx hz hu hm hlen hb hg

end
end Coverage.Direct
