import Coverage.ArcOrder
import Coverage.ArcError
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

theorem arc_visit {p q : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ}
    (d : ArcTrace p q r y a) {i j : ℕ} (hi : i<q) (hj : j<q) :
    ∃ t ≤ q, (arcJump p q)^[t] (r i)=r j := by
  have h (t : ℕ) : (arcJump p q)^[t] (r i) = r (i+t) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',ih,←Nat.add_assoc,d.next]
  by_cases he : i ≤ j
  · exact ⟨j-i,by omega,by rw [h,show i+(j-i)=j by omega]⟩
  exact ⟨j+q-i,by omega,by rw [h,show i+(j+q-i)=j+q by omega,d.rp j]⟩

theorem arc_all_of (O : type_of% @arc_order)
    {p q : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} (d : ArcTrace p q r y a)
    (hq : 306 ≤ q) (hl : 1584*q < 1000*p) (hu : 1000*p < 1586*q) :
    ArcBand p q ∧ ∃ Y A, ArcData p q Y A ∧ A 0 = 1 := by
  have hq' : 0 < q := by omega
  have ht : Set.MapsTo r (range q : Finset ℕ) (range q : Finset ℕ) :=
    fun i _ => mem_range.mpr (d.bound i)
  have hsur := surjOn_of_injOn_of_card_le r ht (O d) le_rfl
  have he (s : ℕ) : ∃ i, i<q ∧ (s<q → r i=s) := by
    by_cases hs : s<q
    · obtain ⟨i,hi,h⟩ := hsur (mem_range.mpr hs)
      exact ⟨i,mem_range.mp hi,fun _ => h⟩
    exact ⟨0,hq',fun h => (hs h).elim⟩
  choose f hf hrf using he
  have hv (i : ℕ) : f (r i)=i%q := by
    apply O d (mem_range.mpr (hf _)) (mem_range.mpr (Nat.mod_lt i hq'))
    rw [d.rp.map_mod_nat,hrf _ (d.bound _)]
  refine ⟨⟨hq,hl,hu,?_⟩,fun s => y (f s),fun s => a (f s),⟨?_,?_,?_,?_⟩,?_⟩
  · intro s hs t ht'
    simpa only [hrf s hs,hrf t ht'] using arc_visit d (hf s) (hf t)
  · intro s hs
    have h := d.step (f s)
    rw [hrf s hs] at h
    have hj : r (f s+1) = arcJump p q s := by rw [d.next,hrf s hs]
    simp only [←hj,hv,d.yp.map_mod_nat]
    exact h
  · exact fun s _ => d.pos (f s)
  · intro s _
    have := d.low (f s)
    omega
  · intro s hs h
    exact d.high (f s) (by rwa [hrf s hs])
  obtain ⟨i,hi,h0,ha⟩ := d.base
  change a (f 0) = 1
  rw [←h0,hv,d.ap.map_mod_nat,ha]

theorem arc_all {p q : ℕ} {r : ℕ → ℕ} {y a : ℕ → ℤ} (d : ArcTrace p q r y a)
    (hq : 306 ≤ q) (hl : 1584*q < 1000*p) (hu : 1000*p < 1586*q) :
    ArcBand p q ∧ ∃ Y A, ArcData p q Y A ∧ A 0 = 1 :=
  arc_all_of arc_order d hq hl hu
end
end Coverage.Direct
