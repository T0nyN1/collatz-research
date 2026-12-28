import Coverage.TrioRingRate
namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

structure RingDoor (x y : ℕ) : Prop where
  low : 3*x+1≤2*y
  high : 16*y≤27*x+2
  base : ∃ u, y=162*u+119

def ringLong (b : Fin 3) : ℕ := if b=0 then 2899 else if b=1 then 3223 else 3709

def ringP (b : Fin 3 × Bool) : ℕ := if b.2 then 27 else 19

def ringQ (b : Fin 3 × Bool) : ℕ := if b.2 then 17 else 12

def ringNumer (b : Fin 3 × Bool) : ℕ :=
  let v := 243*ringLong b.1 + 2048*251
  if b.2 then 243*v + 2^19*251 else v

structure RingStep (b : Fin 3 × Bool) (y z : ℕ) : Prop where
  hit : F (ringP b) y=z
  weight : odds (ringP b) y=ringQ b
  line : 2^ringP b*z=3^ringQ b*y+ringNumer b

theorem ring_word_step {a b c d n : ℕ} {v : Fin 3 × Bool} (h : RingStep v a b)
    (g : RingStep v c d) (hm : a ≡ c [MOD 3^n]) : b ≡ d [MOD 3^(n+12)] := by
  have ht : 12≤ringQ v := by unfold ringQ;split <;> omega
  have hx := (hm.mul_left' (3^ringQ v)).add_right (ringNumer v)
  rw [←h.line,←g.line,←pow_add] at hx
  apply Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 2 by decide).pow (n+12) (ringP v))
  exact Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 (by omega)) hx

theorem ring_take {α β : Type} [Inhabited β] {N : ℕ}
    (P : ℕ → α → Prop) (R : α → α → β → Prop) (hs : ∃ a, P 0 a)
    (hn : ∀ i<N, ∀ a, P i a → ∃ b c, P (i+1) b ∧ R a b c) :
    ∃ (u : ℕ → α) (w : ℕ → β), (∀ i≤N, P i (u i)) ∧
      ∀ i<N, R (u i) (u (i+1)) (w i) := by
  induction N generalizing P with
  | zero =>
    obtain ⟨a,ha⟩ := hs
    exact ⟨fun _ => a,fun _ => default,fun i hi => by rw [show i=0 by omega];exact ha,
      fun i hi => by omega⟩
  | succ N ih =>
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,c,hb,hc⟩ := hn 0 (by omega) a ha
    let Q := fun i x => P (i+1) x ∧ (i=0 → x=b)
    have hq : ∀ i<N, ∀ x, Q i x → ∃ y d, Q (i+1) y ∧ R x y d := by
      intro i hi x hx
      obtain ⟨y,d,hy,hd⟩ := hn (i+1) (by omega) x hx.1
      exact ⟨y,d,⟨hy,by omega⟩,hd⟩
    obtain ⟨u,w,hu,hw⟩ := ih Q ⟨b,hb,fun _ => rfl⟩ hq
    let U : ℕ → α := fun | 0 => a | i+1 => u i
    let W : ℕ → β := fun | 0 => c | i+1 => w i
    refine ⟨U,W,?_,?_⟩
    · rintro (_|i) hi
      · exact ha
      exact (hu i (by omega)).1
    rintro (_|i) hi
    · change R a (u 0) c
      rwa [(hu 0 (by omega)).2 rfl]
    exact hw i (by omega)

theorem ring_short_mod_of (Arg0 : type_of% @ring_word_step) {x i j h K : ℕ} {y : ℕ → ℕ} {w : ℕ → Fin 3 × Bool}
    (hd : ∀ k≤K, RingDoor x (y k)) (hs : ∀ k<K, RingStep (w k) (y k) (y (k+1)))
    (he : ∀ k<h, w (i+k)=w (j+k)) (ha : i+h≤K) (hb : j+h≤K) :
    y (i+h) ≡ y (j+h) [MOD 3^(4+12*h)] := by
  induction h with
  | zero =>
    obtain ⟨u,hu⟩ := (hd i (by omega)).base
    obtain ⟨v,hv⟩ := (hd j (by omega)).base
    change y i%81=y j%81
    omega
  | succ h ih =>
    have ht := hs (i+h) (by omega)
    rw [he h (by omega)] at ht
    rw [←Nat.add_assoc,←Nat.add_assoc j,show 4+12*(h+1)=4+12*h+12 by omega]
    exact Arg0 ht (hs _ (by omega)) (ih (fun k hk => he k (by omega)) (by omega) (by omega))

theorem ring_short_mod {x i j h K : ℕ} {y : ℕ → ℕ} {w : ℕ → Fin 3 × Bool}
    (hd : ∀ k≤K, RingDoor x (y k)) (hs : ∀ k<K, RingStep (w k) (y k) (y (k+1)))
    (he : ∀ k<h, w (i+k)=w (j+k)) (ha : i+h≤K) (hb : j+h≤K) :
    y (i+h) ≡ y (j+h) [MOD 3^(4+12*h)] :=
  ring_short_mod_of ring_word_step hd hs he ha hb

theorem ring_short_repeat_of (Arg0 : type_of% @ring_short_mod) {x h K : ℕ} {y : ℕ → ℕ} {w : ℕ → Fin 3 × Bool}
    (hd : ∀ k≤K, RingDoor x (y k)) (hs : ∀ k<K, RingStep (w k) (y k) (y (k+1)))
    (hu : x≤3^(4+12*h)) (hk : 6^h+h≤K) :
    ∃ i j, i<j ∧ j≤6^h ∧ y (i+h)=y (j+h) := by
  let f (i : Fin (6^h+1)) (k : Fin h) := w (i.val+k.val)
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.reduceMul];omega)
  have ht := Arg0 (i:=a.val) (j:=b.val) (h:=h) hd hs
    (fun k hk => congrFun he ⟨k,hk⟩) (by omega) (by omega)
  have hm : y (a.val+h)=y (b.val+h) := by
    have h₁ := (hd (a.val+h) (by omega)).low
    have h₂ := (hd (a.val+h) (by omega)).high
    have h₃ := (hd (b.val+h) (by omega)).low
    have h₄ := (hd (b.val+h) (by omega)).high
    apply ht.eq_of_abs_lt
    rw [abs_lt]
    omega
  rcases lt_or_gt_of_ne hne with h₁|h₁
  · exact ⟨a.val,b.val,h₁,by omega,hm⟩
  exact ⟨b.val,a.val,h₁,by omega,hm.symm⟩

theorem ring_short_repeat {x h K : ℕ} {y : ℕ → ℕ} {w : ℕ → Fin 3 × Bool}
    (hd : ∀ k≤K, RingDoor x (y k)) (hs : ∀ k<K, RingStep (w k) (y k) (y (k+1)))
    (hu : x≤3^(4+12*h)) (hk : 6^h+h≤K) :
    ∃ i j, i<j ∧ j≤6^h ∧ y (i+h)=y (j+h) :=
  ring_short_repeat_of ring_short_mod hd hs hu hk

theorem ring_short_route {K : ℕ} {y : ℕ → ℕ} {w : ℕ → Fin 3 × Bool}
    (hs : ∀ k<K, RingStep (w k) (y k) (y (k+1))) (i k : ℕ) (hk : i+k≤K) :
    ∃ p, k≤p ∧ F p (y i)=y (i+k) ∧ odds p (y i)≤17*k := by
  induction k with
  | zero => exact ⟨0,le_rfl,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨p,hp,hf,ho⟩ := ih (by omega)
    have h₁ : 0<ringP (w (i+k)) := by unfold ringP;split <;> omega
    have h₂ : ringQ (w (i+k))≤17 := by unfold ringQ;split <;> omega
    refine ⟨p+ringP (w (i+k)),by omega,?_,?_⟩
    · rw [addF,hf,←Nat.add_assoc]
      exact (hs _ (by omega)).hit
    rw [odds_add,hf,(hs _ (by omega)).weight]
    omega

theorem ring_short_stop_of (Arg0 : type_of% @ring_short_repeat) (Arg1 : type_of% @ring_short_route) (Arg2 : type_of% @ring_rate_stop) {x h K M : ℕ} {y : ℕ → ℕ} {w : ℕ → Fin 3 × Bool} (hx : 196608≤x)
    (hd : ∀ k≤K, RingDoor x (y k)) (hs : ∀ k<K, RingStep (w k) (y k) (y (k+1)))
    (hu : x≤3^(4+12*h)) (hm : ∀ k<h,3^(4+12*k)<x) (hk : 6^h+h≤K)
    (hlen : 27*K+40≤M)
    (hw : ∀ i≤K, ∀ t, odds t (y i)+27*i+30≤M → F t (y i)%2=1 → x≤F t (y i)) : False := by
  obtain ⟨i,j,hij,hj,he⟩ := Arg0 (h:=h) hd hs hu hk
  obtain ⟨p,hp,hf,ho⟩ := Arg1 hs (i+h) (j-i) (by omega)
  rw [show i+h+(j-i)=j+h by omega,←he] at hf
  have hn := (hd (i+h) (by omega)).low
  obtain ⟨v,hv⟩ := (hd (i+h) (by omega)).base
  have hpos : 0<odds p (y (i+h)) := by
    have ht := arc_before (x:=y (i+h)) (show 1≤p by omega)
    change 0+y (i+h)%2≤_ at ht
    omega
  refine Arg2 (h:=h) hx (by omega) (by omega) ?_ hpos hf rfl (by omega) hm
  intro t ht
  have := arc_before (x:=y (i+h)) ht.le
  exact hw (i+h) (by omega) t (by omega)

theorem ring_short_stop {x h K M : ℕ} {y : ℕ → ℕ} {w : ℕ → Fin 3 × Bool} (hx : 196608≤x)
    (hd : ∀ k≤K, RingDoor x (y k)) (hs : ∀ k<K, RingStep (w k) (y k) (y (k+1)))
    (hu : x≤3^(4+12*h)) (hm : ∀ k<h,3^(4+12*k)<x) (hk : 6^h+h≤K)
    (hlen : 27*K+40≤M)
    (hw : ∀ i≤K, ∀ t, odds t (y i)+27*i+30≤M → F t (y i)%2=1 → x≤F t (y i)) : False :=
  ring_short_stop_of ring_short_repeat ring_short_route ring_rate_stop hx hd hs hu hm hk hlen hw

end
end Coverage.GcdAttack.Trio
