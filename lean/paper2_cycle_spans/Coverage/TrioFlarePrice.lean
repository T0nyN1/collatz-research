import Coverage.FlankBack
import Coverage.TrioFlarePair
import Coverage.TrioTailPair

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


/-- Either orientation is allowed. The input side pays h, the new pair pays j. -/
theorem flare_price_of (Arg0 : type_of% @flare_pair) (Arg1 : type_of% @flank_move) (Arg2 : type_of% @flank_back) {x v g L y z h t D j b k s f : ℕ} (p : Meter x v g L)
    (hl : Flank x y z t) (a : TailRow D 0 7 j b k) (hf : 0<f) (hs : s≤k)
    (hy : F h y+7=3^(2*D+3-s)*f) (hz : F h z+1=3^(3*D+2-s)*f)
    (he : 3≤2*D+3-s) (hu : 2≤3*D+2-s) : L+h≤t+j := by
  obtain ⟨w,_,_,hw,ht⟩ := Arg0 a hf hs
  have hp : 27≤3^(2*D+3-s)*f :=
    le_trans (Nat.pow_le_pow_right (by decide : 0<3) he) (Nat.le_mul_of_pos_right _ hf)
  have hq : 9≤3^(3*D+2-s)*f :=
    le_trans (Nat.pow_le_pow_right (by decide : 0<3) hu) (Nat.le_mul_of_pos_right _ hf)
  obtain ⟨hn,hx⟩ := Arg1 hl (rfl : F h y=F h y) (rfl : F h z=F h z)
    (by omega) (by omega)
  have hm := Arg2 hx (show F j (9*w+2)=F h y by omega)
    (show F j w=F h z by omega)
  rcases hm with ⟨hb,ht⟩|⟨hb,ht⟩
  · have := p.first (w:=w) (Or.inl ⟨hb,rfl⟩) ht
    omega
  have := p.first (w:=w) (Or.inr ⟨hb,rfl⟩) ht
  omega

theorem flare_price {x v g L y z h t D j b k s f : ℕ} (p : Meter x v g L)
    (hl : Flank x y z t) (a : TailRow D 0 7 j b k) (hf : 0<f) (hs : s≤k)
    (hy : F h y+7=3^(2*D+3-s)*f) (hz : F h z+1=3^(3*D+2-s)*f)
    (he : 3≤2*D+3-s) (hu : 2≤3*D+2-s) : L+h≤t+j :=
  flare_price_of flare_pair flank_move flank_back p hl a hf hs hy hz he hu

theorem flare_adjacent_of (Arg0 : type_of% @tail_trace) (Arg1 : type_of% @flare_price) {x v g L d t D j b k f : ℕ} (p : Meter x v g L)
    (h : Flank x (4*d-1) (4*d) t) (a : TailRow D 0 7 j b k)
    (hd : d+1=2^(3*D+2)*f) (hf : 0<f) : L+(3*D+4)≤t+j := by
  obtain ⟨hy,hz⟩ := Arg0 hf hd
  exact Arg1 (s:=0) p h a hf (by omega) hy hz (by omega) (by omega)

theorem flare_adjacent {x v g L d t D j b k f : ℕ} (p : Meter x v g L)
    (h : Flank x (4*d-1) (4*d) t) (a : TailRow D 0 7 j b k)
    (hd : d+1=2^(3*D+2)*f) (hf : 0<f) : L+(3*D+4)≤t+j :=
  flare_adjacent_of tail_trace flare_price p h a hd hf

theorem flare_branch_of (Arg0 : type_of% @tall_trace) (Arg1 : type_of% @flare_price) {x v g L w t D j b k f : ℕ} (p : Meter x v g L)
    (h : Flank x (9*w+2) (3*w+2) t) (a : TailRow D 0 7 j b k)
    (hw : w+1=8^D*f) (hf : 0<f) (hd : 0<D) (hk : 0<k) : L+3*D≤t+j := by
  obtain ⟨hy,hz⟩ := Arg0 hw
  apply Arg1 (s:=1) (h:=3*D) p h a hf (by omega) _ _ (by omega) (by omega)
  · simpa only [show 2*D+3-1=2*D+2 by omega] using hy
  simpa only [show 3*D+2-1=3*D+1 by omega] using hz

theorem flare_branch {x v g L w t D j b k f : ℕ} (p : Meter x v g L)
    (h : Flank x (9*w+2) (3*w+2) t) (a : TailRow D 0 7 j b k)
    (hw : w+1=8^D*f) (hf : 0<f) (hd : 0<D) (hk : 0<k) : L+3*D≤t+j :=
  flare_branch_of tall_trace flare_price p h a hw hf hd hk

end
end Coverage.GcdAttack.Trio

