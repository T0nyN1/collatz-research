import Coverage.RayRoot
namespace Coverage.Guard
open Collatz InverseBudget InverseOpt FirstMerge Finset

def scaled (t z : ℕ) := 2^t*(F t z+1)

theorem scale_even {t z : ℕ} (h : F t z%2 = 0) :
    scaled (t+1) z = scaled t z + 2^t := by
  have hh : 2*(F (t+1) z+1) = (F t z+1)+1 := by
    change 2*(orbit T (t+1) z+1) = _
    rw [orbit_succ']
    change 2*(T (F t z)+1) = _
    simp only [T,h,ite_true]
    omega
  rw [scaled,pow_succ,mul_assoc,hh,scaled];ring

theorem scale_odd {t z : ℕ} (h : F t z%2 = 1) :
    scaled (t+1) z = 3*scaled t z := by
  have hh : 2*(F (t+1) z+1) = 3*(F t z+1) := by
    change 2*(orbit T (t+1) z+1) = _
    rw [orbit_succ']
    change 2*(T (F t z)+1) = _
    norm_num [T,h]
    omega
  rw [scaled,pow_succ,mul_assoc,hh,scaled];ring

theorem squeeze (t z k d : ℕ) (hk : odds t z=k) (ht : t=k+d) :
    3^k*(z+1) ≤ scaled t z ∧ scaled t z ≤ 3^k*(z+2^d) ∧
      (0<d → 3^k*(z+1) < scaled t z) := by
  induction t generalizing k d with
  | zero =>
    have hk' : k=0 := by omega
    have hd : d=0 := by omega
    simp [hk',hd,scaled,F]
  | succ t ih =>
    rw [odds] at hk
    change odds t z + F t z % 2 = k at hk
    rcases Nat.mod_two_eq_zero_or_one (F t z) with h | h
    · have hd : 0<d := by have := odds_time t z;omega
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      have htd : t=k+d := by omega
      obtain ⟨h1,h2,_⟩ := ih k d (by omega) htd
      rw [scale_even h]
      have hp : 0<2^t := by positivity
      refine ⟨by omega,?_,fun _ => by omega⟩
      have hg : 2^t ≤ 3^k*2^d := by
        rw [htd,pow_add];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      rw [pow_succ]
      linarith only [h2,hg]
    have hk' : 0<k := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
    obtain ⟨h1,h2,h3⟩ := ih k d (by omega) (by omega)
    rw [scale_odd h,pow_succ',mul_assoc,mul_assoc]
    exact ⟨Nat.mul_le_mul_left _ h1,Nat.mul_le_mul_left _ h2,
      fun hd => Nat.mul_lt_mul_of_pos_left (h3 hd) (by decide)⟩

theorem trace_odd {L q t z d : ℕ} (he : F t z+1=3^L*q)
    (ho : odds t z=L) (ht : t=L+d) (hz : z%2=1) (hL : 0<L) :
    ∃ u, z+u=2^d*(2^L*q) ∧ u%2=1 ∧ 1≤u ∧ u≤2^d ∧ (0<d → 1<u) := by
  have hs : scaled t z = 3^L*(2^d*(2^L*q)) := by
    rw [scaled,he,ht,pow_add];ring
  obtain ⟨h1,h2,h3⟩ := squeeze t z L d ho ht
  rw [hs] at h1 h2 h3
  have hp : 0 < 3^L := by positivity
  have hl := Nat.le_of_mul_le_mul_left h1 hp
  have hu := Nat.le_of_mul_le_mul_left h2 hp
  have hh := fun hd => Nat.lt_of_mul_lt_mul_left (h3 hd)
  obtain ⟨u,he'⟩ := Nat.exists_eq_add_of_le (show z≤2^d*(2^L*q) by omega)
  have h0 : 2^d*(2^L*q)%2=0 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    rw [pow_succ',mul_assoc 2,mul_left_comm (2^d)]
    omega
  exact ⟨u,he'.symm,by omega,by omega,by omega,fun hd => by have := hh hd;omega⟩

end Coverage.Guard
