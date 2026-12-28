import Coverage.ElevenReturn
import Coverage.ElevenStop
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

theorem eleven_force_of (G : type_of% @eleven_group) (B : type_of% @ring_no_fives)
    (R : type_of% @eleven_return) (D : type_of% @eleven_stop)
    {x h K M : ℕ} (hx : 196608≤x) (hu : x≤3^(2+13*h))
    (hm : ∀ k<h,3^(2+13*k)<x) (hk : 4*(elevenCap h+1)+h≤K) (y : ℕ → ℕ)
    (hlen : 33*K+47≤M) (hd : ∀ i≤3*K+3, RingDoor x (y i))
    (hw : ∀ i≤3*K+3, ∀ t, odds t (y i)+11*i+14≤M → F t (y i)%2=1 → x≤F t (y i))
    (hs : ∀ i<3*K+3, ElevenEdge (y i) (y (i+1))) : False := by
  let P := fun i a => ∃ j, j≤3*i+2 ∧ RingSeven (y j) (y (j+1)) ∧ a=y j
  let T₁ := fun a b c => ElevenMove c a b
  have start : ∃ a, P 0 a := by
    rcases hs 0 (by omega) with a|a
    · exact ⟨_,0,by omega,a,rfl⟩
    rcases hs 1 (by omega) with b|b
    · exact ⟨_,1,by omega,b,rfl⟩
    exact ⟨_,2,by omega,eleven_third_of B hx (hd 0 (by omega)) (hd 1 (by omega))
      (hd 2 (by omega)) (hd 3 (by omega)) a b (hs 2 (by omega)),rfl⟩
  have move : ∀ i<K, ∀ a, P i a → ∃ b c, P (i+1) b ∧ T₁ a b c := by
    rintro i hi _ ⟨j,hj,hv,rfl⟩
    rcases G hx (hd j (by omega)) (hd (j+1) (by omega)) (hd (j+2) (by omega))
        (hd (j+3) (by omega)) (hd (j+4) (by omega)) hv (hs (j+1) (by omega))
        (hs (j+2) (by omega)) (hs (j+3) (by omega)) with ⟨v,hv',ha⟩|⟨v,hv',ha⟩
    · exact ⟨_,v,⟨j+2,by omega,ha,rfl⟩,hv'⟩
    exact ⟨_,v,⟨j+3,by omega,ha,rfl⟩,hv'⟩
  obtain ⟨u,w,h₁,h₂⟩ := ring_take P T₁ start move
  have H : ElevenTrack x K u w := by
    refine ⟨hx,?_,h₂⟩
    intro i hi
    obtain ⟨j,hj,hv,he⟩ := h₁ i hi
    rw [he]
    exact eleven_head (hd j (by omega)) (hd (j+1) (by omega)) hv
  obtain ⟨i,p,hi,hp,he,hpos,hq,hb⟩ := R H hu hk
  have hn := (H.head i hi).low
  refine D hx (by omega) hp ?_ hpos he rfl hm hq
  intro t ht
  have lh := arc_before (x:=u i) ht.le
  obtain ⟨j,hj,_,he'⟩ := h₁ i hi
  rw [he'] at lh hb ⊢
  exact hw j (by omega) t (by omega)

theorem eleven_force {x h K M : ℕ} (hx : 196608≤x) (hu : x≤3^(2+13*h))
    (hm : ∀ k<h,3^(2+13*k)<x) (hk : 4*(elevenCap h+1)+h≤K) (y : ℕ → ℕ)
    (hlen : 33*K+47≤M) (hd : ∀ i≤3*K+3, RingDoor x (y i))
    (hw : ∀ i≤3*K+3, ∀ t, odds t (y i)+11*i+14≤M → F t (y i)%2=1 → x≤F t (y i))
    (hs : ∀ i<3*K+3, ElevenEdge (y i) (y (i+1))) : False :=
  eleven_force_of eleven_group ring_no_fives eleven_return eleven_stop hx hu hm hk y hlen hd hw hs

end
end Coverage.Direct
