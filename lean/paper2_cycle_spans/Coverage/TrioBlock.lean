import Coverage.TrioExtract
import Coverage.TrioCountEnergy
import Coverage.TrioCountSplit
import Coverage.TrioParams
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large

theorem trio_block_of (S : type_of% @trio_split) (E : type_of% @trio_energy)
    (B : type_of% @trio_params)
    {M t s D n : ℕ} {g : ℕ → Bool} {f : Fin M → ℕ → ℤ}
    (hn : 251≤n) (ht : t=661*n/50+8) (hs : s=93*n/50) (hm : 64*53^n<M*4^n)
    (hg : ∀ i, g i=false → g (i+1)=true)
    (hh : ∀ i, g i=true → g (i+1)=true → g (i+2)=false)
    (hc : ((Finset.range t).filter (fun i => g i=true)).card=D)
    (hd : 80*D≤47*t) (hf : TrioBits t g f) : False := by
  have hs' : s+3*D+2≤2*t := by omega
  obtain ⟨u,v,a,b,c,hu,hv,hb,cov⟩ := S g hg hh hc hs'
  let x := fun i (j : Fin u) => f i (a j)
  let y := fun i (j : Fin v) => (f i (b j),f i (b j+1))
  let z := fun i (j : Fin s) => f i (c j)
  have hy (i j) : y i j=(0,0) ∨ y i j=(1,0) ∨ y i j=(1,1) := by
    have h := hf.down i _ (hb j).2
    have h₁ := hf.bit i (b j)
    have h₂ := hf.bit i (b j+1)
    simp only [y,Prod.mk.injEq]
    omega
  have ha (i j k l m w) (h₁ : x i+x j+x k=x l+x m+x w)
      (h₂ : y i+y j+y k=y l+y m+y w) (h₃ : z i+z j+z k=z l+z m+z w) :
      [i,j,k].Perm [l,m,w] := by
    apply hf.unique
    intro r hr hr'
    rcases cov r hr hr' with ⟨o,rfl⟩|⟨o,rfl⟩|⟨o,rfl⟩|⟨o,rfl⟩
    · exact congrFun h₁ o
    · exact congrArg Prod.fst (congrFun h₂ o)
    · exact congrArg Prod.snd (congrFun h₂ o)
    exact congrFun h₃ o
  have he := E x y z (fun i j => hf.bit i (a j)) hy (fun i j => hf.bit i (c j)) ha
  exact B hn ht hs hm hu hv hd (he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))

theorem trio_block
    {M t s D n : ℕ} {g : ℕ → Bool} {f : Fin M → ℕ → ℤ}
    (hn : 251≤n) (ht : t=661*n/50+8) (hs : s=93*n/50) (hm : 64*53^n<M*4^n)
    (hg : ∀ i, g i=false → g (i+1)=true)
    (hh : ∀ i, g i=true → g (i+1)=true → g (i+2)=false)
    (hc : ((Finset.range t).filter (fun i => g i=true)).card=D)
    (hd : 80*D≤47*t) (hf : TrioBits t g f) : False :=
  trio_block_of trio_split trio_energy trio_params hn ht hs hm hg hh hc hd hf
end
end Coverage.Direct
