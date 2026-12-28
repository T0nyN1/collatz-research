import Coverage.CrossRun
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def CrossRow (x p q m i t : ℕ) : Prop :=
  ∀ j L A, j ≡ i [MOD m] → 0<L → L<q → q*A=p*L → CrossMove x L A m j →
    arcOdd x (j+t+L)=8*arcOdd x (j+t)+1

theorem cross_phase_step (i m : ℕ) : i+m ≡ i [MOD m] := by
  unfold Nat.ModEq
  rw [Nat.add_mod_right]

theorem cross_layer_of (V : type_of% @cross_date) (S : type_of% @cross_scale)
    {x p q i m k : ℕ} (l : ArcLoop x p q) (ht : CrossCap x p q)
    (hm : 0<m) (hu : m<q) (he : m=q/(q.gcd p)) (ha : q*k=p*m)
    (hs : CrossMove x m k m (i+m)) : ∃ t<m, CrossRow x p q m i t := by
  have c := S l
  obtain ⟨t,ht',hs'⟩ := cross_in_run c hm hu hs
  have hh := (V l ht ha hs').1
  refine ⟨t,ht',?_⟩
  intro j L A hj h₁ h₂ hal hmov
  obtain ⟨s,hsl,hss⟩ := cross_in_run c h₁ h₂ hmov
  obtain ⟨hd,hc⟩ := V l ht hal hss
  have hv : i+m+t ≡ j+s [MOD m] := by
    have hj' := cross_reduce (x:=x) (q:=q) (p:=p) (i:=i+m+t) (j:=j+s)
      (by omega) (le_antisymm (hd _) (hh _))
    rwa [←he] at hj'
  have hs' : t%m=s%m := Nat.ModEq.add_left_cancel ((cross_phase_step i m).trans hj.symm) hv
  rw [Nat.mod_eq_of_lt ht',Nat.mod_eq_of_lt hsl] at hs'
  exact hs'.symm ▸ hc

theorem cross_layer {x p q i m k : ℕ} (l : ArcLoop x p q) (ht : CrossCap x p q)
    (hm : 0<m) (hu : m<q) (he : m=q/(q.gcd p)) (ha : q*k=p*m)
    (hs : CrossMove x m k m (i+m)) : ∃ t<m, CrossRow x p q m i t :=
  cross_layer_of cross_date cross_scale l ht hm hu he ha hs
end
end Coverage.Direct
