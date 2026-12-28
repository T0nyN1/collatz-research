import Coverage.FourthAnchorWord
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct

def anchorSieve (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_,_ => false
  | n+1,r,v,b,m,z =>
    let d := if p ≤ q+r then 1 else 2
    let f := arcJump p q r
    let a := (v+1)%2
    let h := (3*v*b)%4
    (if z+1<d ∨ m<a then true else
      anchorSieve p q n f ((3*(v+b*a)+1)/2) (3*b) ((m-a)/2) (z+1-d)) &&
    (if d<z+1 ∨ m<h then true else
      anchorSieve p q n f (3*(v+b*h)/4) (3*b) ((m-h)/4) (z+2-d))

theorem first_residue {u v b j : ℕ} (hb : b%2=1) (he : 2*u=3*(v+b*j)+1) :
    j%2=(v+1)%2 ∧ u=(3*(v+b*((v+1)%2))+1)/2+3*b*(j/2) := by
  have h₁ : b*j=2*((b/2)*j)+j := by
    calc
      _ = (2*(b/2)+1)*j := by rw [show 2*(b/2)+1=b by omega]
      _ = _ := by ring
  have hh : j%2=(v+1)%2 := by omega
  have h₂ : 2*u=3*(v+b*(j%2))+1+2*(3*b*(j/2)) := by
    rw [he]
    nth_rw 1 [show j=j%2+2*(j/2) by omega]
    ring
  rw [hh] at h₂
  exact ⟨hh,by omega⟩

theorem second_residue {u v b j : ℕ} (hb : b%2=1) (he : 4*u=3*(v+b*j)) :
    j%4=(3*v*b)%4 ∧ u=3*(v+b*((3*v*b)%4))/4+3*b*(j/4) := by
  let k := b/2
  have h₁ : b*b=4*(k*k+k)+1 := by rw [show b=2*k+1 by unfold k;omega];ring
  have ht : 3*v*b+4*(j*(3*(k*k+k)+1))=4*(u*b)+j := by
    rw [←mul_assoc 4 u b,he]
    calc
      _ = 3*v*b+j*(3*(4*(k*k+k)+1)+1) := by ring
      _ = _ := by rw [←h₁];ring
  have hh : j%4=(3*v*b)%4 := by omega
  have h₂ : 4*u=3*(v+b*(j%4))+4*(3*b*(j/4)) := by
    rw [he]
    nth_rw 1 [show j=j%4+4*(j/4) by omega]
    ring
  rw [hh] at h₂
  exact ⟨hh,by omega⟩

theorem anchor_sieve_false {p q : ℕ} {y a : ℕ → ℤ} (B : Board p q y a) (n : ℕ)
    {r v b m z j : ℕ} (hr : r<q) (hb : b%2=1) (hm : j ≤ m)
    (h : beside y a r (v+b*j) z) : anchorSieve p q n r v b m z=false := by
  induction n generalizing r v b m z j with
  | zero => rfl
  | succ n ih =>
    have hs := arc_lt B.band hr
    have hb' : (3*b)%2=1 := by omega
    rw [anchorSieve]
    rcases next_half B hr h with ⟨hd,u,he,hu⟩|⟨hd,u,he,hu⟩
    · obtain ⟨hw,hv⟩ := first_residue hb he
      rw [hv] at hu
      rw [ite_eq_right (by omega),ih hs hb' (by omega : j/2 ≤ (m-(v+1)%2)/2) hu,
        Bool.false_and]
    obtain ⟨hw,hv⟩ := second_residue hb he
    rw [hv] at hu
    rw [ite_eq_right (by omega : ¬((if p ≤ q+r then 1 else 2)<z+1 ∨ m<(3*v*b)%4)),
      ih hs hb' (by omega : j/4 ≤ (m-(3*v*b)%4)/4) hu,Bool.and_false]

end Coverage.CoprimeAttack.Fourth

