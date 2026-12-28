import Coverage.GateFull
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


open Coverage.GcdAttack.Trio

def SpurAt (x y : ℕ) : Prop := ∃ a, 0<a ∧ a<x ∧ ∃ j,F j a=y

def SpurHit (x z : ℕ) : Prop := ∃ i,SpurAt x (F i z)

def SpurShape (n : ℕ) : Prop :=
  ∃ b r, 1<b ∧ b%2=1 ∧ (n=2*b ∨ (n=4*b ∧ b%4=3)) ∧ FirstEven b r ∧ F r b%4=2

theorem SpurAt.run {x y : ℕ} (h : SpurAt x y) (s : ℕ) : SpurAt x (F s y) := by
  obtain ⟨a,ha,hx,j,rfl⟩ := h
  exact ⟨a,ha,hx,j+s,by rw [addF]⟩

theorem SpurHit.back {x z y t : ℕ} (he : F t z=y) (h : SpurHit x y) : SpurHit x z := by
  obtain ⟨i,hi⟩ := h
  exact ⟨t+i,by rw [addF,he];exact hi⟩

theorem spur_low {x y : ℕ} (hp : 0<y) (hh : y<x) : SpurHit x y :=
  ⟨0,y,hp,hh,0,rfl⟩

theorem spur_two (b : ℕ) : F 1 (2*b)=b := by
  change T (2*b)=b
  unfold T;split <;> omega

theorem spur_four (b : ℕ) : F 2 (4*b)=b := by
  change T (T (4*b))=b
  unfold T;split_ifs <;> omega

theorem spur_source_of (G : type_of% @peak_gate)
    {x y : ℕ} (hy : 1<y) (ho : y%4≠0)
    (ha : SpurAt x (y-1)) (hb : SpurAt x (3*y+2)) : SpurHit x y := by
  obtain ⟨s,_,hr⟩ := G hy ho
  refine ⟨s,?_⟩
  rcases hr with hr|hr
  · rw [hr];exact hb.run s
  rw [hr];exact ha.run s

theorem spur_source {x y : ℕ} (hy : 1<y) (ho : y%4≠0)
    (ha : SpurAt x (y-1)) (hb : SpurAt x (3*y+2)) : SpurHit x y :=
  spur_source_of peak_gate hy ho ha hb

end
end Coverage.Direct
