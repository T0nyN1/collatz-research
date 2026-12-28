import Coverage.ElevenMatch
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

theorem eleven_word {K m h : ℕ} {w : ℕ → ℕ} (H : ElevenSpacing K w)
    (hm : m<K) (hd : 3≤w m) (hb : m+1+h≤K) :
    ElevenWord (fun k => w (m+1+k)) h := by
  intro i hi
  refine ⟨H.bound _ (by omega),?_⟩
  intro hv
  have hl : 2 ≤ i := by
    by_contra! hh
    interval_cases i
    · exact hv.not_gt (H.double m (by omega) hd)
    exact hv.not_gt (H.triple m (by omega) hd)
  refine ⟨hl,?_,?_⟩
  · by_contra! ht
    have hs := H.double _ (by omega) ht
    rw [show m+1+(i-1)+1=m+1+i by omega] at hs
    exact hv.not_gt hs
  by_contra! ht
  have hs := H.triple _ (by omega) ht
  rw [show m+1+(i-2)+2=m+1+i by omega] at hs
  exact hv.not_gt hs

theorem eleven_route {x K : ℕ} {y w : ℕ → ℕ} (H : ElevenTrack x K y w)
    (i k : ℕ) (hk : i+k≤K) :
    ∃ p, k≤p ∧ F p (y i)=y (i+k) ∧ odds p (y i)≤17*k := by
  induction k with
  | zero => exact ⟨0,le_rfl,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨p,hp,hf,ho⟩ := ih (by omega)
    have h₁ : 0<elevenP (w (i+k)) := by unfold elevenP;split <;> omega
    have h₂ : elevenQ (w (i+k))≤17 := by unfold elevenQ;split <;> omega
    refine ⟨p+elevenP (w (i+k)),by omega,?_,?_⟩
    · rw [addF,hf,←Nat.add_assoc]
      exact (H.move _ (by omega)).hit
    rw [odds_add,hf,(H.move _ (by omega)).weight]
    omega

theorem eleven_return_of (A : type_of% @eleven_cap) (S : type_of% @eleven_order)
    (D : type_of% @eleven_match) {x h K : ℕ} {y w : ℕ → ℕ} (H : ElevenTrack x K y w)
    (hu : x≤3^(2+13*h)) (hk : 4*(elevenCap h+1)+h≤K) :
    ∃ i p, i≤K ∧ 0<p ∧ F p (y i)=y i ∧ 0<odds p (y i) ∧
      odds p (y i)≤85*elevenCap h ∧ odds p (y i)+17*i≤17*K := by
  have hs := S H
  have pos : 0<h := by
    by_contra! hh
    rw [show h=0 by omega] at hu
    have := H.size
    omega
  have ht := (A h).2.1 pos
  have pick (i : Fin (elevenCap h+1)) :
      ∃ j, 4*i.val≤j ∧ j≤4*i.val+3 ∧ 3≤w j := by
    rcases hs.four (4*i.val) (by omega) with g|g|g|g <;>
      exact ⟨_,by omega,by omega,g⟩
  choose j hj using pick
  let b (i : Fin (elevenCap h+1)) := j i+1
  have info (i : Fin (elevenCap h+1)) : 4*i.val < b i ∧ b i≤4*i.val+4 ∧ b i+h≤K ∧
      ElevenWord (fun k => w (b i+k)) h := by
    obtain ⟨g₁,g₂,g₃⟩ := hj i
    unfold b
    exact ⟨by omega,by omega,by omega,eleven_word hs (by omega) g₃ (by omega)⟩
  let f (i : Fin (elevenCap h+1)) : Fin (elevenCap h) :=
    ⟨elevenKey (fun k => w (b i+k)) h,eleven_key_lt (info i).2.2.2⟩
  obtain ⟨u,v,hne,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have take (u v : Fin (elevenCap h+1)) (hv : u<v) (hf : f u=f v) :
      0<b u ∧ b u<b v ∧ b v≤4*elevenCap h+4 ∧ y (b u+h)=y (b v+h) := by
    obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := info u
    obtain ⟨hv₁,hv₂,hv₃,hv₄⟩ := info v
    exact ⟨by omega,by omega,by omega,D H hu hu₃ hv₃ hu₄ hv₄ (congrArg Fin.val hf)⟩
  have hit : ∃ i j, 0 < i ∧ i<j ∧ j≤4*elevenCap h+4 ∧ y (i+h)=y (j+h) := by
    rcases lt_or_gt_of_ne hne with h₁|h₁
    · exact ⟨_,_,take u v h₁ hf⟩
    exact ⟨_,_,take v u h₁ hf.symm⟩
  obtain ⟨i,j,hi₀,hi,hj,he⟩ := hit
  obtain ⟨p,hp,hf',ho⟩ := eleven_route H (i+h) (j-i) (by omega)
  rw [show i+h+(j-i)=j+h by omega,←he] at hf'
  have hpos : 0<odds p (y (i+h)) := by
    obtain ⟨v,hv⟩ := (H.head (i+h) (by omega)).base
    have hw := arc_before (x:=y (i+h)) (show 1≤p by omega)
    change 0+y (i+h)%2≤_ at hw
    omega
  exact ⟨_,p,by omega,by omega,hf',hpos,by omega,by omega⟩

theorem eleven_return {x h K : ℕ} {y w : ℕ → ℕ} (H : ElevenTrack x K y w)
    (hu : x≤3^(2+13*h)) (hk : 4*(elevenCap h+1)+h≤K) :
    ∃ i p, i≤K ∧ 0<p ∧ F p (y i)=y i ∧ 0<odds p (y i) ∧
      odds p (y i)≤85*elevenCap h ∧ odds p (y i)+17*i≤17*K :=
  eleven_return_of eleven_cap eleven_order eleven_match H hu hk

end
end Coverage.Direct
