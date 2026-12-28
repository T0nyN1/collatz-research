import Coverage.FirstFork
import Coverage.IntoDouble
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem fork_drop_of (B : type_of% @first_fork) (D : type_of% @into_double) :
    ∀ {x R j u : ℕ}, 1 < x → x = 3^R*u →
    3^j ∣ 4^R*u+1 → 2^(j+1)*4^R < 3^(R+j) →
    ∃ a t s, 0 < a ∧ a < x ∧ 2^t ≤ 4*(x+1) ∧ s ≤ t+j+2*R+1 ∧ F s a = F t x := by
  intro x R j u hx h hd hc
  rcases Nat.mod_two_eq_zero_or_one x with he|ho
  · exact ⟨x/2,1,0,by omega,by omega,by norm_num;omega,by omega,
      by change x/2=T x;rw [T,ite_eq_left he]⟩
  obtain ⟨r,hr⟩ := first_even x
  obtain ⟨hp,hb⟩ := B hx ho hr
  have ht : 2^(r+2) ≤ 4*(x+1) := by rw [pow_add];omega
  rcases hb with ⟨_,hs⟩|⟨_,hs⟩
  · exact ⟨x/2,r+2,r+1,by omega,by omega,ht,by omega,hs⟩
  have hu : 0 < u := by by_contra! hh;rw [show u=0 by omega,mul_zero] at h;omega
  obtain ⟨a,ha,hl,hm⟩ := D hu hd hc
  rw [←h] at hl hm
  exact ⟨a,r+2,j+2*R+(r+3),ha,hl,ht,by omega,by rw [addF,hm,hs]⟩

theorem fork_drop {x R j u : ℕ} (hx : 1 < x) (h : x = 3^R*u)
    (hd : 3^j ∣ 4^R*u+1) (hc : 2^(j+1)*4^R < 3^(R+j)) :
    ∃ a t s, 0 < a ∧ a < x ∧ 2^t ≤ 4*(x+1) ∧ s ≤ t+j+2*R+1 ∧ F s a = F t x :=
  fork_drop_of first_fork into_double hx h hd hc
end
end Coverage.Direct
