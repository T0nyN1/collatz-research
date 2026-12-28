import Coverage.TurnOrigin
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem turn_horizon_of (P : type_of% @turn_path)
    {x v : ℕ} (hx : LeastBad x) (hb : Bad (9*v+2)) (hv : AltVia x v) :
    ∃ L, ∀ {t w}, TurnTrace v t w → t<L := by
  have hp : 0<v := by have := bad_large hb;omega
  have h₁ : ∃ L,F L v=1 := by
    by_contra! he
    obtain ⟨a,_,hl,ht⟩ := hv
    exact hl.not_ge (hx.2 a (ht.bad ⟨hp,he⟩))
  obtain ⟨L,hL⟩ := h₁
  refine ⟨L,?_⟩
  intro t w h
  by_contra! hh
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show L≤t+1 by omega)
  have hs : F (t+1) v≤2 := by
    rw [hu,addF,hL]
    have he : F u 1=1 ∨ F u 1=2 := Coverage.one_small u
    omega
  have hf : Bad (F (t+1) (9*v+2)) := hb.along (t+1)
  rcases P h 1 (by decide) with ⟨hg,hj⟩|⟨hg,hj⟩
  · rw [hj] at hs
    rw [hg] at hf
    have hw : w≤4 := by change T w≤2 at hs;unfold T at hs;split at hs <;> omega
    have hn : Bad (9*w+2) := Pay.bad_back (t:=1) hf
    have hs := bad_large (hn.along 16)
    interval_cases w <;> revert hs <;> decide
  · have hi : 5≤F (t+1) (9*v+2) := bad_large hf
    rw [hg] at hi
    rw [hj] at hs
    change 5≤T w at hi
    change T (9*w+2)≤2 at hs
    unfold T at hi hs
    split_ifs at hi hs <;> omega

theorem turn_horizon {x v : ℕ} (hx : LeastBad x) (hb : Bad (9*v+2)) (hv : AltVia x v) :
    ∃ L, ∀ {t w}, TurnTrace v t w → t<L :=
  turn_horizon_of turn_path hx hb hv

end
end Coverage.Direct
