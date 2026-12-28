import Coverage.ApPick
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_whole (hd : 0<d) (h : ∀ x, x<d → Light 1 (strand f d x)) :
    Light 1 f := by
  let v : Fin d × ℕ → ℝ := fun p => charge 1 f (d*p.2+p.1.val)
  have hv : Summable v := by
    refine (summable_prod_of_nonneg (fun p => charge_nn _ _ _)).mpr ⟨?_,Summable.of_finite⟩
    intro x
    refine Summable.of_nonneg_of_le (fun _ => charge_nn _ _ _) ?_ (h x x.isLt)
    intro n
    simp only [charge_one,strand]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    exact_mod_cast Nat.add_le_add_right ((Nat.le_mul_of_pos_left n hd).trans
      (Nat.le_add_right _ x.val)) 1
  let i : ℕ → Fin d × ℕ := fun n => (⟨n%d,Nat.mod_lt _ hd⟩,n/d)
  have he (n : ℕ) : d*(i n).2+(i n).1.val=n := Nat.div_add_mod n d
  have hi : Function.Injective i := fun m n e => (he m).symm.trans (by rw [e,he])
  unfold Light
  convert hv.comp_injective hi using 1
  funext n
  change charge 1 f n=charge 1 f (d*(i n).2+(i n).1.val)
  rw [he]

end
end Coverage.Shade
