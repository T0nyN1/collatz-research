import Coverage.LeastFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

/-- Six types of unordered pairs, followed by the common endpoint M. -/
inductive ForkTag where
  | S | W | V | D | G | C | M
  deriving DecidableEq

def ForkTag.slope (z : ForkTag) (p : Bool) : ℕ :=
  if p then match z with
    | .W => 9
    | .S | .V | .D => 3
    | _ => 1
  else 1

def ForkTag.offset (z : ForkTag) (p : Bool) : ℕ :=
  if p then match z with
    | .S | .W | .V => 2
    | .D | .C => 1
    | .G => 4
    | .M => 0
  else match z with
    | .V | .D => 1
    | _ => 0

def ForkTag.atValue (z : ForkTag) (p : Bool) (v : ℕ) : ℕ := z.slope p*v+z.offset p

def ForkTag.carries (z : ForkTag) (v a b : ℕ) : Prop :=
  ∃ p, a=z.atValue p v ∧ b=z.atValue (!p) v

/-- One affine transition at a residue of the pair parameter. -/
structure ForkRow where
  src : ForkTag
  len : ℕ
  res : ℕ
  dst : ForkTag
  mul : ℕ
  add : ℕ
  flip : Bool
  deriving DecidableEq

def ForkRow.side (r : ForkRow) (p : Bool) : Bool := if p then !r.flip else r.flip

def ForkRow.valid (r : ForkRow) : Prop :=
  0<r.len ∧ r.res<2^r.len ∧
  ∀ p, F r.len (r.src.atValue p r.res)=r.dst.atValue (r.side p) r.add ∧
    3^odds r.len (r.src.atValue p r.res)*r.src.slope p=r.dst.slope (r.side p)*r.mul

instance (r : ForkRow) : Decidable r.valid := by unfold ForkRow.valid; infer_instance

def forkRows : List ForkRow :=
  [⟨.S,1,1,.S,3,2,false⟩,
   ⟨.S,2,0,.W,1,0,false⟩,
   ⟨.S,2,2,.M,3,2,false⟩,
   ⟨.W,2,2,.V,3,1,false⟩,
   ⟨.W,2,3,.D,9,7,false⟩,
   ⟨.W,5,25,.D,27,21,false⟩,
   ⟨.W,6,41,.G,243,157,true⟩,
   ⟨.V,1,0,.C,3,1,true⟩,
   ⟨.V,2,1,.D,3,1,false⟩,
   ⟨.V,5,11,.D,9,3,false⟩,
   ⟨.V,6,59,.G,81,76,true⟩,
   ⟨.D,1,1,.V,1,0,false⟩,
   ⟨.D,2,0,.D,3,0,false⟩,
   ⟨.D,3,6,.G,27,22,true⟩,
   ⟨.D,6,50,.D,27,21,false⟩,
   ⟨.G,2,0,.C,1,0,false⟩,
   ⟨.G,4,6,.D,3,1,true⟩,
   ⟨.G,4,1,.D,3,0,true⟩,
   ⟨.G,5,2,.C,9,1,false⟩,
   ⟨.G,5,14,.G,27,13,false⟩,
   ⟨.G,5,25,.G,27,22,false⟩,
   ⟨.G,5,13,.C,9,4,false⟩,
   ⟨.G,6,10,.W,9,2,false⟩,
   ⟨.G,6,42,.W,3,2,false⟩,
   ⟨.G,6,21,.W,3,1,false⟩,
   ⟨.G,6,53,.W,9,8,false⟩,
   ⟨.C,1,0,.S,1,0,false⟩,
   ⟨.C,1,1,.V,1,0,true⟩]

theorem fork_rows_checked : ∀ r ∈ forkRows, r.valid := by decide

theorem ForkRow.compute (r : ForkRow) (h : r.valid) (p : Bool) (u : ℕ) :
    F r.len (r.src.atValue p (r.res+2^r.len*u))=
      r.dst.atValue (r.side p) (r.mul*u+r.add) := by
  have he := (Coverage.shift r.len (r.src.atValue p r.res) (r.src.slope p*u)).2.2
  change F r.len _=F r.len (r.src.atValue p r.res)+_ at he
  obtain ⟨hv,hm⟩ := h.2.2 p
  rw [show r.src.atValue p (r.res+2^r.len*u)=
       r.src.atValue p r.res+2^r.len*(r.src.slope p*u) by unfold ForkTag.atValue; ring,
     he,hv,←Nat.mul_assoc,hm]
  unfold ForkTag.atValue
  ring

theorem ForkRow.propagate {r : ForkRow} {u a b : ℕ} (h : r.valid)
    (e : r.src.carries (r.res+2^r.len*u) a b) :
    r.dst.carries (r.mul*u+r.add) (F r.len a) (F r.len b) := by
  obtain ⟨p,rfl,rfl⟩ := e
  exact ⟨r.side p,r.compute h p u,by
    rw [r.compute h (!p) u,show r.side (!p)= !(r.side p) by cases p <;> simp [ForkRow.side]]⟩

inductive ForkSweep : ForkTag → ℕ → ℕ → ForkTag → ℕ → Prop
  | empty (z : ForkTag) (v : ℕ) : ForkSweep z v 0 z v
  | append {z : ForkTag} {v t : ℕ} (r : ForkRow) (hr : r∈forkRows) (u : ℕ) :
      ForkSweep z v t r.src (r.res+2^r.len*u) →
      ForkSweep z v (t+r.len) r.dst (r.mul*u+r.add)

theorem ForkSweep.carries {y z : ForkTag} {u v t a b : ℕ} (h : ForkSweep y u t z v)
    (e : y.carries u a b) : z.carries v (F t a) (F t b) := by
  induction h with
  | empty => exact e
  | append r hr i _ ih =>
    rw [addF,addF]
    exact ForkRow.propagate (fork_rows_checked r hr) ih

theorem fork_sweep {x t v : ℕ} {z : ForkTag} (hx : x%2=1)
    (h : ForkSweep .S (x/2) t z v) : z.carries v (F t (x/2)) (F (t+1) x) := by
  rw [Nat.add_comm t 1,addF 1 t]
  apply h.carries
  refine ⟨false,?_,?_⟩
  · simp [ForkTag.atValue,ForkTag.slope,ForkTag.offset]
  · change T x=3*(x/2)+2
    unfold T
    split_ifs <;> omega

theorem fork_net_drop_of (S1 : type_of% @fork_sweep) {x t v : ℕ} (hp : 1<x) (hx : x%2=1)
    (h : ForkSweep .S (x/2) t .M v) :
    0<x/2 ∧ x/2<x ∧ F t (x/2)=v ∧ F (t+1) x=v := by
  obtain ⟨p,ha,hb⟩ := S1 hx h
  cases p <;> simp [ForkTag.atValue,ForkTag.slope,ForkTag.offset] at ha hb <;> omega

theorem fork_net_drop {x t v : ℕ} (hp : 1<x) (hx : x%2=1)
    (h : ForkSweep .S (x/2) t .M v) :
    0<x/2 ∧ x/2<x ∧ F t (x/2)=v ∧ F (t+1) x=v :=
  fork_net_drop_of fork_sweep hp hx h

theorem least_net_drop_of (D1 : type_of% @fork_net_drop) {x t v : ℕ} (hb : LeastBad x) (hx : x%2=1) :
    ¬ForkSweep .S (x/2) t .M v := by
  intro h
  obtain ⟨_,hl,h1,h2⟩ := D1 (by have := bad_large hb.1;omega) hx h
  have hv : Bad (F t (x/2)) := by rw [h1,←h2]; exact hb.1.along _
  exact hl.not_ge (hb.2 _ (Pay.bad_back (t:=t) hv))

theorem least_net_drop {x t v : ℕ} (hb : LeastBad x) (hx : x%2=1) :
    ¬ForkSweep .S (x/2) t .M v :=
  least_net_drop_of fork_net_drop hb hx

private theorem fork_net_small {z : ForkTag} {v a b : ℕ}
    (h : z.carries v a b) (ha : a≤2) : b≤20 := by
  obtain ⟨p,hu,hv⟩ := h
  cases z <;> cases p <;>
    simp [ForkTag.atValue,ForkTag.slope,ForkTag.offset] at hu hv <;> omega

private theorem fork_net_large {a : ℕ} (h : Bad a) : 20<a := by
  have finite : ∀ i<21, 0 < i → F 20 i≤2 := by decide
  have hh : 5≤F 20 a := bad_large (h.along 20)
  have ha := h.1
  by_contra! hn
  exact (show 2< F 20 a by omega).not_ge (finite _ (by omega) ha)

theorem least_net_horizon_of (T1 : type_of% @fork_sweep) {x : ℕ} (hb : LeastBad x) (hx : x%2=1) :
    ∃ L : ℕ, ∀ {t v : ℕ} {z : ForkTag}, L≤t → ¬ForkSweep .S (x/2) t z v := by
  have hl := bad_large hb.1
  have hh : ∃ L, F L (x/2)=1 := by
    by_contra! h
    have : Bad (x/2) := ⟨by omega,h⟩
    have := hb.2 _ this
    omega
  obtain ⟨L,hL⟩ := hh
  refine ⟨L,?_⟩
  intro t v z ht h
  have hi : 20<F (t+1) x := fork_net_large (hb.1.along _)
  apply hi.not_ge
  apply fork_net_small (T1 hx h)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ht
  rw [hu,addF L u,hL]
  have hd : F u 1=1 ∨ F u 1=2 := Coverage.one_small u
  omega

theorem least_net_horizon {x : ℕ} (hb : LeastBad x) (hx : x%2=1) :
    ∃ L : ℕ, ∀ {t v : ℕ} {z : ForkTag}, L≤t → ¬ForkSweep .S (x/2) t z v :=
  least_net_horizon_of fork_sweep hb hx

def ForkTag.outside (z : ForkTag) (v : ℕ) : Prop :=
  ∀ r ∈ forkRows, r.src=z → v%2^r.len≠r.res

theorem least_net_escape_of (H : type_of% @least_net_horizon) (D1 : type_of% @least_net_drop) (M1 : type_of% @fork_rows_checked) {x : ℕ} (hb : LeastBad x) (hx : x%2=1) :
    ∃ t z v, ForkSweep .S (x/2) t z v ∧ z≠.M ∧ z.outside v := by
  obtain ⟨L,hL⟩ := H hb hx
  by_contra! h
  have reach (i : ℕ) : ∃ t z v, i≤t ∧ ForkSweep .S (x/2) t z v := by
    induction i with
    | zero => exact ⟨0,.S,_,le_rfl,.empty _ _⟩
    | succ i ih =>
      obtain ⟨t,z,v,ht,p⟩ := ih
      have hz : z≠.M := by rintro rfl; exact D1 hb hx p
      have hrow := h t z v p hz
      unfold ForkTag.outside at hrow
      push Not at hrow
      obtain ⟨r,hr,hz',hv⟩ := hrow
      have hl := (M1 r hr).1
      have hq : v=r.res+2^r.len*(v/2^r.len) := by rw [←hv,Nat.mod_add_div]
      rw [←hz',hq] at p
      exact ⟨t+r.len,_,_,by omega,.append r hr _ p⟩
  obtain ⟨_,_,_,ht,p⟩ := reach L
  exact hL ht p

theorem least_net_escape {x : ℕ} (hb : LeastBad x) (hx : x%2=1) :
    ∃ t z v, ForkSweep .S (x/2) t z v ∧ z≠.M ∧ z.outside v :=
  least_net_escape_of least_net_horizon least_net_drop fork_rows_checked hb hx

end
end Coverage.Direct

