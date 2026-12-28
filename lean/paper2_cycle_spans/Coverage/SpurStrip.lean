import Coverage.SpurThin
import Coverage.SpurResolve
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


theorem spur_strip_of (G : type_of% @spur_thin) (R : type_of% @spur_resolve)
    {x w : ℕ} (H : SpurFunds x w) (hw : w%3=0)
    (hn : (9*w-5)%2=0) (hs : (9*w-5)%8≠0) :
    SpurHit x (9*w-5) ∨ SpurShape (9*w-5) := by
  have h₀ := H.pos
  let n := 9*w-5
  have ha : SpurAt x (n/2-1) := by
    have he : F 2 (6*w-5)=n/2-1 := by
      change T (T (6*w-5))=n/2-1
      unfold T n; split_ifs <;> omega
    rw [←he]
    exact H.six.run 2
  by_cases hh : n%4=0
  · let b := n/4
    have hb : 1<b := by unfold b n;omega
    have ho : b%2=1 := by unfold b n at *;omega
    have he : n=4*b := by unfold b;omega
    by_cases hk : b%4=1
    · exact Or.inl (R H hw he hk)
    have h3 : b%4=3 := by omega
    rw [show n/2-1=2*b-1 by omega] at ha
    rcases G hb ho (Or.inr ⟨h3,ha⟩) with h|⟨r,hr,hu⟩
    · exact Or.inl (h.back (show F 2 n=b by rw [he];exact spur_four _))
    exact Or.inr ⟨b,r,hb,ho,Or.inr ⟨he,h3⟩,hr,hu⟩
  have hb : 1<n/2 := by unfold n;omega
  have ho : n/2%2=1 := by unfold n at *;omega
  have he : n=2*(n/2) := by unfold n;omega
  rcases G hb ho (Or.inl ha) with h|⟨r,hr,hu⟩
  · exact Or.inl (h.back (show F 1 n=n/2 by conv => lhs; rw [he,spur_two]))
  exact Or.inr ⟨_,r,hb,ho,Or.inl he,hr,hu⟩

theorem spur_strip {x w : ℕ} (H : SpurFunds x w) (hw : w%3=0)
    (hn : (9*w-5)%2=0) (hs : (9*w-5)%8≠0) :
    SpurHit x (9*w-5) ∨ SpurShape (9*w-5) :=
  spur_strip_of spur_thin spur_resolve H hw hn hs

end
end Coverage.Direct
