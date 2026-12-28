import Coverage.ShadeSplitRoot
import Coverage.ShadeMeetRoot
import Coverage.ShadeMany
import Coverage.ShadeCountRoot
/-!
# Paper 1, Part I: the exponent 0.801 criteria

Wrapper file; it adds no declarations. (Same imports and `#print axioms` commands as the wrapper
of the internal minimal project; only this comment was rewritten for the public copy, T307,
2026-12-28.) All modules in its import closure are byte-identical to the internal minimal project.
Headline results (namespace `Coverage.Shade`):
* `shade_equal`      : `Preserved f → (Light high (defect f) ↔ ∀ n, 0 < n → f n = f 1)`
* `shade_split_root` : `AllReachOne ↔ LightSet splitAt`
* `shade_meet_root`  : `AllReachOne ↔ LightSet unjoined`
* `shade_many`       : counterexample ⇒ for `s < high`, infinitely many `k` with
                       `C·(2^s)^k < hits splitAt k ≤ hits unjoined k`
* `shade_count_root` : `AllReachOne ↔ SparseJoins` (`SparseJoins` is an open condition, not proved)
Here `high = 4/5 + 1/1000`.
-/
#print axioms Coverage.Shade.shade_equal
#print axioms Coverage.Shade.shade_split_root
#print axioms Coverage.Shade.shade_meet_root
#print axioms Coverage.Shade.shade_many
#print axioms Coverage.Shade.shade_count_root
