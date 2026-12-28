import Coverage.TrioRingPulse
import Coverage.LiftPast
namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section
open Coverage.RayAttack.Large.Half

theorem ring_tick_step {z : ℕ} (hz : 0<z) (i : ℕ) :
    arcTick z (i+1)=arcTick z i+arcLen z i := by
  have := (arc_time hz i).2.2.1
  unfold arcLen at *
  omega

theorem ring_band_floor {x z M : ℕ} (hz : 0<z) (H : Segment x M (arcOdd z) (arcLen z))
    (i t : ℕ) (ht : odds t (arcOdd z i)+i≤M) (ho : F t (arcOdd z i)%2=1) :
    x≤F t (arcOdd z i) := by
  have h₁ : F (arcTick z i+t) z%2=1 := by rw [addF];exact ho
  have h₂ : odds (arcTick z i+t) z≤M := by
    rw [odds_add,(arc_time hz i).1]
    unfold arcOdd at ht
    omega
  have h₃ := (H.band _ h₂).1
  unfold arcOdd at h₃
  rw [arc_unique hz rfl h₁,addF] at h₃
  exact h₃

theorem ring_short_corridor_of (Arg0 : type_of% @lift_past) (Arg1 : type_of% @lift_cheap) {x z M : ℕ} (hz : 0<z) (H : Segment x M (arcOdd z) (arcLen z))
    (no : ¬ LiftVisit x M (arcOdd z)) (i : ℕ) (hl : i+4≤M) (he : arcLen z (i+3)=3) :
    RingDoor x (arcOdd z (i+4)) ∧ arcTick z (i+4)=arcTick z i+7 ∧
      ∃ u, arcOdd z i=256*u+187 ∧ arcOdd z (i+4)=162*u+119 := by
  obtain ⟨h₁,h₂,h₃,u,hu,_,_,hw,hv⟩ := Arg0 H no (i:=i) (by omega) he
  have h₄ := (Arg1 H no).high _ (by omega) he
  have h₅ := (H.band (i+3) (by omega)).2.1
  refine ⟨⟨by omega,by omega,u,hv⟩,?_,u,hu,hv⟩
  rw [ring_tick_step hz (i+3),ring_tick_step hz (i+2),
    ring_tick_step hz (i+1),ring_tick_step hz i,h₁,h₂,h₃,he]

theorem ring_short_corridor {x z M : ℕ} (hz : 0<z) (H : Segment x M (arcOdd z) (arcLen z))
    (no : ¬ LiftVisit x M (arcOdd z)) (i : ℕ) (hl : i+4≤M) (he : arcLen z (i+3)=3) :
    RingDoor x (arcOdd z (i+4)) ∧ arcTick z (i+4)=arcTick z i+7 ∧
      ∃ u, arcOdd z i=256*u+187 ∧ arcOdd z (i+4)=162*u+119 :=
  ring_short_corridor_of lift_past lift_cheap hz H no i hl he

theorem ring_short_neighbors_of (Arg0 : type_of% @ring_short_corridor) (Arg1 : type_of% @ring_pulse) {x z i j M : ℕ} (hx : 196608≤x) (hz : 0<z)
    (H : Segment x M (arcOdd z) (arcLen z)) (no : ¬ LiftVisit x M (arcOdd z)) (htop : j+4≤M)
    (hi : arcLen z (i+3)=3) (hj : arcLen z (j+3)=3) (hl : i<j) (hu : j ≤ i+9) :
    RingFive (arcOdd z (i+4)) (arcOdd z (j+4)) ∨
    RingSeven (arcOdd z (i+4)) (arcOdd z (j+4)) := by
  have ha := (Arg0 hz H no i (by omega) hi).1
  obtain ⟨hb',ht,u,hw,hv⟩ := Arg0 hz H no j htop hj
  have hm : arcTick z (i+4)≤arcTick z (j+4) := by
    by_contra! h
    have h₁ := arc_before (x:=z) h.le
    rw [(arc_time hz _).1,(arc_time hz _).1] at h₁
    omega
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hm
  have hf : F p (arcOdd z (i+4))=arcOdd z (j+4) := by unfold arcOdd;rw [hp,addF]
  have ho : odds p (arcOdd z (i+4))=j-i := by
    have hq := (arc_time hz (j+4)).1
    rw [hp,odds_add,(arc_time hz _).1] at hq
    unfold arcOdd
    omega
  refine Arg1 ha hb' ?_ hf ho (by omega) (by omega) ?_
  · intro t ht hh
    have := arc_before (x:=arcOdd z (i+4)) ht.le
    exact hx.trans (ring_band_floor hz H (i+4) t (by omega) hh)
  intro k hk
  have ht' : arcTick z j=arcTick z (i+4)+k := by omega
  refine ⟨u,?_,hv⟩
  rw [←hw]
  unfold arcOdd
  rw [ht',addF]

theorem ring_short_neighbors {x z i j M : ℕ} (hx : 196608≤x) (hz : 0<z)
    (H : Segment x M (arcOdd z) (arcLen z)) (no : ¬ LiftVisit x M (arcOdd z)) (htop : j+4≤M)
    (hi : arcLen z (i+3)=3) (hj : arcLen z (j+3)=3) (hl : i<j) (hu : j ≤ i+9) :
    RingFive (arcOdd z (i+4)) (arcOdd z (j+4)) ∨
    RingSeven (arcOdd z (i+4)) (arcOdd z (j+4)) :=
  ring_short_neighbors_of ring_short_corridor ring_pulse hx hz H no htop hi hj hl hu

theorem ring_window_aux_of (Arg0 : type_of% @ring_short_neighbors) (Arg1 : type_of% @ring_short_blocks) (Arg2 : type_of% @ring_short_corridor) {x z h M : ℕ} (hx : 196608≤x) (hz : 0<z)
    (hu : x≤3^(4+12*h)) (hm : ∀ k<h,3^(4+12*k)<x)
    (hlen : 27*(6^h+h)+40≤M)
    (H : Segment x M (arcOdd z) (arcLen z)) (no : ¬ LiftVisit x M (arcOdd z)) :
    ∃ i, i+9≤M ∧ ∀ k<9, arcLen z (i+k)≠3 := by
  by_contra! hs
  let K := 6^h+h
  have hK : 27*K+40≤M := hlen
  let P := fun i a => ∃ j, j≤9*i+8 ∧ arcLen z (j+3)=3 ∧ a=arcOdd z (j+4)
  let R := fun a b (_ : Unit) => RingFive a b ∨ RingSeven a b
  have start : ∃ a, P 0 a := by
    obtain ⟨k,hk,hk'⟩ := hs 3 (by omega)
    exact ⟨_,k,by omega,by rwa [show k+3=3+k by omega],rfl⟩
  have move : ∀ i<3*K+3, ∀ a, P i a → ∃ b c, P (i+1) b ∧ R a b c := by
    rintro i hi _ ⟨j,hj,hv,rfl⟩
    obtain ⟨k,hk,hk'⟩ := hs (j+4) (by omega)
    have he : arcLen z (j+1+k+3)=3 := by rwa [show j+1+k+3=j+4+k by omega]
    exact ⟨_,(),⟨j+1+k,by omega,he,rfl⟩,
      Arg0 hx hz H no (by omega) hv he (by omega) (by omega)⟩
  obtain ⟨u,_,h₁,h₂⟩ := ring_take P R start move
  refine Arg1 (K:=K) hx hu hm le_rfl u hK ?_ ?_ h₂
  · intro i hi
    obtain ⟨j,hj,hv,he⟩ := h₁ i hi
    rw [he]
    exact (Arg2 hz H no j (by omega) hv).1
  intro i hi t ht
  obtain ⟨j,hj,_,he⟩ := h₁ i hi
  rw [he] at ht ⊢
  exact ring_band_floor hz H (j+4) t (by omega)

theorem ring_window_aux {x z h M : ℕ} (hx : 196608≤x) (hz : 0<z)
    (hu : x≤3^(4+12*h)) (hm : ∀ k<h,3^(4+12*k)<x)
    (hlen : 27*(6^h+h)+40≤M)
    (H : Segment x M (arcOdd z) (arcLen z)) (no : ¬ LiftVisit x M (arcOdd z)) :
    ∃ i, i+9≤M ∧ ∀ k<9, arcLen z (i+k)≠3 :=
  ring_window_aux_of ring_short_neighbors ring_short_blocks ring_short_corridor hx hz hu hm hlen H no

theorem ring_visit_of (Arg0 : type_of% @arc_time) (Arg1 : type_of% @ring_window_aux) (Arg2 : type_of% @lift_cheap) {x z h M : ℕ} (hx : 196608≤x) (hz : 0<z)
    (hu : x≤3^(4+12*h)) (hm : ∀ k<h,3^(4+12*k)<x)
    (hlen : 27*(6^h+h)+40≤M) (hb : ∀ i≤M, 2*arcOdd z i≤9*x)
    (hg : ∀ i, i+9≤M → ∃ k<9, 2<arcLen z (i+k)) : LiftVisit x M (arcOdd z) := by
  by_contra no
  have H : Segment x M (arcOdd z) (arcLen z) := by
    refine ⟨by omega,?_,?_⟩
    · intro i hi
      have ho := (Arg0 hz i).2.1
      refine ⟨?_,hb i hi,ho⟩
      by_contra! h
      exact no ⟨_,by omega,h,i,hi,0,by decide,rfl⟩
    intro i _
    exact (Arg0 hz i).2.2
  obtain ⟨i,hi,he⟩ := Arg1 hx hz hu hm hlen H no
  obtain ⟨k,hk,hv⟩ := hg i hi
  have h₁ := (Arg2 H no).cap (i+k) (by omega)
  exact he k hk (by omega)

theorem ring_visit {x z h M : ℕ} (hx : 196608≤x) (hz : 0<z)
    (hu : x≤3^(4+12*h)) (hm : ∀ k<h,3^(4+12*k)<x)
    (hlen : 27*(6^h+h)+40≤M) (hb : ∀ i≤M, 2*arcOdd z i≤9*x)
    (hg : ∀ i, i+9≤M → ∃ k<9, 2<arcLen z (i+k)) : LiftVisit x M (arcOdd z) :=
  ring_visit_of arc_time ring_window_aux lift_cheap hx hz hu hm hlen hb hg

theorem ring_window_of (Arg0 : type_of% @ring_visit) {x z h M : ℕ} (hx : LeastBad x) (hz : Bad z)
    (hu : x≤3^(4+12*h)) (hm : ∀ k<h,3^(4+12*k)<x) (hlen : 27*(6^h+h)+40≤M) :
    (∃ i≤M, 9*x<2*arcOdd z i) ∨ ∃ i, i+9≤M ∧ ∀ k<9, arcLen z (i+k)≤2 := by
  by_contra! he
  obtain ⟨a,_,ha,_,_,j,_,hf⟩ := Arg0 (Pay.low_floor Pay.low_check hx.1) hz.1
    hu hm hlen he.1 he.2
  have hv : Bad (F j a) := by rw [hf];exact hz.along _
  exact ha.not_ge (hx.2 _ (Pay.bad_back (t:=j) hv))

theorem ring_window {x z h M : ℕ} (hx : LeastBad x) (hz : Bad z)
    (hu : x≤3^(4+12*h)) (hm : ∀ k<h,3^(4+12*k)<x) (hlen : 27*(6^h+h)+40≤M) :
    (∃ i≤M, 9*x<2*arcOdd z i) ∨ ∃ i, i+9≤M ∧ ∀ k<9, arcLen z (i+k)≤2 :=
  ring_window_of ring_visit hx hz hu hm hlen

theorem ring_reclock {z : ℕ} (hz : 0<z) (N i : ℕ) :
    arcOdd (arcOdd z N) i=arcOdd z (N+i) ∧
    arcLen (arcOdd z N) i=arcLen z (N+i) := by
  have hs := (arc_time hz N).2.1
  have hv : 0<arcOdd z N := by omega
  have hh (j : ℕ) : arcTick z (N+j)=arcTick z N+arcTick (arcOdd z N) j := by
    apply arc_unique hz
    · rw [odds_add,(arc_time hz N).1]
      exact congrArg (N+·) (arc_time hv j).1
    rw [addF]
    exact (arc_time hv j).2.1
  constructor
  · unfold arcOdd
    rw [hh i,addF]
    rfl
  unfold arcLen
  rw [Nat.add_assoc N i 1,hh (i+1),hh i]
  omega

theorem ring_leave_of (Arg0 : type_of% @ring_window) {x z : ℕ} (hx : LeastBad x) (hz : Bad z)
    (hb : ∀ i, 2*arcOdd z i≤9*x) (N : ℕ) :
    ∃ i≥N, ∀ k<9, arcLen z (i+k)≤2 := by
  have h₀ : ∃ h : ℕ, x≤3^(4+12*h) :=
    ⟨x,(Nat.lt_pow_self (n:=x) (by decide : 1<3)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  let h := Nat.find h₀
  have hv : Bad (arcOdd z N) := hz.along _
  rcases Arg0 (h:=h) hx hv (Nat.find_spec h₀)
      (fun k hk => lt_of_not_ge (Nat.find_min h₀ hk)) le_rfl with ⟨i,_,hi⟩|⟨i,_,hi⟩
  · rw [(ring_reclock hz.1 N i).1] at hi
    exact False.elim (hi.not_ge (hb _))
  refine ⟨N+i,by omega,?_⟩
  intro k hk
  rw [Nat.add_assoc,←(ring_reclock hz.1 N (i+k)).2]
  exact hi k hk

theorem ring_leave {x z : ℕ} (hx : LeastBad x) (hz : Bad z)
    (hb : ∀ i, 2*arcOdd z i≤9*x) (N : ℕ) :
    ∃ i≥N, ∀ k<9, arcLen z (i+k)≤2 :=
  ring_leave_of ring_window hx hz hb N

end
end Coverage.GcdAttack.Trio
