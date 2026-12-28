# Lean status of the results of *Adjacent Collatz Orbits and Progression Pairs*

This file accompanies the technical report *Adjacent Collatz Orbits and Progression Pairs: Subcritical Criteria and Finite-Clock Non-Meeting Bounds* (`paper1_adjacent_orbits.pdf`) in the record doi:10.5281/zenodo.25729305. It lists every result of the report that has a Lean counterpart and says, for each, where the formal proof is in `lean-sources.zip` or why it is not there.

## The released projects

| Directory in `lean-sources.zip` | Part | Entry modules |
|---|---|---|
| `paper1_part1_adjacent_orbits/` | Part I | `Paper1.Exponent801` (the exponent-801/1000 results, including the depth-8 certificate), `Paper1.Conditional` (results kept from the exponent-one and progression parts) |
| `paper1_part2_finite_clocks/` | Part II | `Paper1B.Main` |

- Both projects are pruned copies of the minimal projects described in the Lean section of the report:
  - only `import` blocks were changed (3 files in Part I, 15 files in Part II);
  - the wrapper module `Paper1.Conditional` was added to Part I; it adds no declaration;
  - no declaration text was changed;
  - because of the smaller scope, the tactics produced different proof terms, for the same statements, in 3 theorems of Part I and 1 of Part II.
  - after the checks, the comments of `Collatz/Basic/Defs.lean` were translated from Chinese into English; its code is unchanged (identical once comments are removed; the same kernel type and value for each of its 47 declarations).
- Both projects were compiled from scratch, module by module.
- They were replayed with `leanchecker --fresh`, which uses Lean's own kernel, and checked by nanoda, a kernel implementation written independently of Lean's (22,549 and 32,296 declarations, no errors).
- The `lakefile.toml` files have not been tested with `lake`. Each project's README gives the module-by-module build commands.

## Conventions

- **Namespace.** Declarations are in the namespace `Coverage.Shade` unless a fuller name is given.
- **Modules.** A module `Coverage.X` is the file `Coverage/X.lean` of the project.
- **Released.** The declaration is present verbatim in the released project, compiles there, and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` (or a subset).
- **What "released" does not cover.** It says nothing about whether the Lean statement means what the report says. That correspondence is set out in the report's appendix "Map from statements to Lean declarations" and in its appendix of verbatim statements.
- **Theorem numbers** refer to `paper1_adjacent_orbits.pdf`.
- **Why a declaration is not released.** There are two reasons:
  - **M.** Its dependency closure contains a Lean port of L. Mazur's formalization of the positive lower density of predecessors, entered through `back_dense`. The port is not redistributed. The formal proof needs Mazur's original sources, which are available from the original author.
  - **F.** The declaration does not itself depend on that formalization. It is in the same source file (`Coverage/ApBudget.lean`) as a declaration of type M, and files were not split, so the file is not included.

## Part I: released (`paper1_part1_adjacent_orbits/`)

| Result in the report | Lean declarations | Module(s) | Entry module |
|---|---|---|---|
| Lemma 2.2(a) | `Preserved.basic`, `Preserved.steady` | `Coverage.EndPin`, `Coverage.ShadeEqual` | `Paper1.Conditional`, `Paper1.Exponent801` |
| Lemma 2.2(b) | `FirstMerge.short_of_all`, `FirstMerge.ordinary_of_short` | `FirstMerge.Goal` | `Paper1.Exponent801` |
| Lemma 2.2(c) | `Preserved.unit` | `Coverage.EndPin` | `Paper1.Conditional` |
| Lemma 2.2(d) | `split_unjoined`, `comes_kept` | `Coverage.ShadeMeetRoot`, `Coverage.ShadeSplitRoot` | `Paper1.Exponent801` |
| Lemma 2.4 (s = 1) | `harm_prefix`, `harm_count` | `Coverage.HarmPrefix`, `Coverage.HarmCount` | `Paper1.Conditional` |
| Lemma 7.1 | `shade_unit`, `shade_space`, `shade_shrink` | `Coverage.ShadeUnit`, `Coverage.ShadeSpace`, `Coverage.ShadeShrink` | `Paper1.Exponent801` |
| Lemma 7.2 | `shade_pair`, `shade_triple`, `defect_even`, `defect_odd`, `defect_side`, `defect_mid` | `Coverage.ShadePair`, `Coverage.ShadeTriple` | `Paper1.Exponent801` |
| Lemma 7.3 | `shade_near`, `shade_primitive` | `Coverage.ShadeNear`, `Coverage.ShadePrimitive` | `Paper1.Exponent801` |
| Proposition 7.4 (f ≥ 0) | `shade_resolve`, `shade_correct`, `shade_sign`, `shade_rigid`, `shade_move`, `shade_both` | `Coverage.ShadeResolve`, `Coverage.ShadeCorrect`, `Coverage.ShadeSign`, `Coverage.ShadeRigid`, `Coverage.ShadeMove`, `Coverage.ShadeBoth` | `Paper1.Exponent801` |
| Lemma 7.5 | `end_layer`, `end_total` | `Coverage.EndLayer`, `Coverage.EndTotal` | `Paper1.Conditional` |
| Lemma 7.6 | `end_sweep`, `end_point`, `end_limit`, `end_fixed`, `end_constant`, `end_tail` | `Coverage.EndSweep`, `Coverage.EndPoint`, `Coverage.EndLimit`, `Coverage.EndFixed`, `Coverage.EndConstant`, `Coverage.EndTail` | `Paper1.Conditional` |
| Proposition 7.7 (f ≥ 0) | `end_odd`, `end_lift`, `end_rec`, `end_every`, `end_full` | `Coverage.EndOdd`, `Coverage.EndLift`, `Coverage.EndRec`, `Coverage.EndEvery`, `Coverage.EndFull` | `Paper1.Conditional` |
| Remark 7.8 | `shade_count_root`, `SparseJoins` | `Coverage.ShadeCountRoot` | `Paper1.Exponent801` |
| Remark A′ | `shade_equal`, `shade_split_root`, `shade_meet_root`, `shade_many` | `Coverage.ShadeEqual`, `Coverage.ShadeSplitRoot`, `Coverage.ShadeMeetRoot`, `Coverage.ShadeMany` | `Paper1.Exponent801` |
| Theorem B | `tint_digits`, `tint_jump`, `tint_flat`, `tint_base`, `tint_band` | `Coverage.TintDigits`, `Coverage.TintJump`, `Coverage.TintFlat`, `Coverage.TintBase`, `Coverage.TintBand` | `Paper1.Exponent801` |
| Corollary 4.3(a) | `tint_root` | `Coverage.TintRoot` | `Paper1.Exponent801` |
| Lemmas A.2 and A.5 (depth 8) | `shade_table`, `shade_ledger`, `shade_radix` | `Coverage.ShadeTable`, `Coverage.ShadeLedger`, `Coverage.ShadeRadix` | `Paper1.Exponent801` |
| Lemma A.3, Proposition A.4 (depth 8) | `shade_edge`, `shade_split`, `shade_grow`, `shade_excess`, `shade_stop`, `shade_kill` | `Coverage.ShadeEdge`, `Coverage.ShadeSplit`, `Coverage.ShadeGrow`, `Coverage.ShadeExcess`, `Coverage.ShadeStop`, `Coverage.ShadeKill` | `Paper1.Exponent801` |
| Lemma 8.2 (under PD) | `end_pin`, `BackDensity` | `Coverage.EndPin` | `Paper1.Conditional` |
| Theorem E(i), conditional form | `end_equal` | `Coverage.EndEqual` | `Paper1.Conditional` |
| Theorem E(iii), conditional form | `end_split_root`, `end_meet_root` | `Coverage.EndSplitRoot`, `Coverage.EndMeetRoot` | `Paper1.Conditional` |
| Theorem C(a), s = 1 (24 of 26 declarations) | `ap_pick`, `ap_stride`, `ap_move`, `ap_refine`, `ap_even`, `ap_peel`, `ap_half`, `ap_double`, `ap_branches`, `ap_word`, `ap_translate`, `ap_base`, `ap_order`, `ap_spin`, `ap_fixed`, `ap_seed`, `ap_fan`, `ap_cover`, `ap_units`, `ap_seven`, `ap_pair`, `ap_patch`, `ap_twist`, `ap_shift` | `Coverage.ApPick`, `Coverage.ApStride`, `Coverage.ApMove`, `Coverage.ApRefine`, `Coverage.ApEven`, `Coverage.ApPeel`, `Coverage.ApHalf`, `Coverage.ApDouble`, `Coverage.ApBranches`, `Coverage.ApWord`, `Coverage.ApTranslate`, `Coverage.ApBase`, `Coverage.ApOrder`, `Coverage.ApSpin`, `Coverage.ApFixed`, `Coverage.ApSeed`, `Coverage.ApFan`, `Coverage.ApCover`, `Coverage.ApUnits`, `Coverage.ApSeven`, `Coverage.ApPair`, `Coverage.ApPatch`, `Coverage.ApTwist`, `Coverage.ApShift` | `Paper1.Conditional` |
| Corollary C′, s = 1 (existential form), part | `late`, `late_mono`, `ap_clock` | `Coverage.ApClock` | `Paper1.Conditional` |

Notes on Part I:
- `BackDensity` is a definition. It states Mazur's theorem: for every a > 0 with 3 ∤ a, the positive integers whose ordinary Collatz orbit reaches a have positive lower density. In the released project, `end_pin`, `end_equal`, `end_split_root` and `end_meet_root` take `BackDensity` as an explicit hypothesis, which is not discharged. These are the conditional forms of the exponent-one results; the report states these results under the same hypothesis (PD).
- `SparseJoins` is a definition expressing the open condition of Remark 7.8.
- The project also contains auxiliary declarations used by the results above, for example `harm_ring`, `shade_prefix` and `shade_often`.

## Part II: released (`paper1_part2_finite_clocks/`)

| Result in the report | Lean declaration | Module | Entry module |
|---|---|---|---|
| Theorem G | `affine_wide` | `Coverage.AffineWide` | `Paper1B.Main` |
| Remark 14.3 | `affine_lower` | `Coverage.AffineLower` | `Paper1B.Main` |
| Theorem H | `ahead_lower` | `Coverage.AheadLower` | `Paper1B.Main` |
| Theorem H′ | `span_count` | `Coverage.SpanCount` | `Paper1B.Main` |
| Corollary S(i), intermediate form | `span_lower` | `Coverage.SpanLower` | `Paper1B.Main` |
| Corollary S(i) | `span_sparse` | `Coverage.SpanSparse` | `Paper1B.Main` |
| Corollary S(ii) | `span_harm` | `Coverage.SpanHarm` | `Paper1B.Main` |
| Corollary S(iii) | `span_necessary` | `Coverage.SpanNecessary` | `Paper1B.Main` |
| Lemma 15.13 (iterated form) | `clock_peel` | `Coverage.ClockPeel` | `Paper1B.Main` |
| Proposition 15.7 | `Coverage.Sep.measure` | `Coverage.Measure` | `Paper1B.Main` |

All ten Part II declarations are released. None of them uses a constant of the port.

## Part I: not released

| Result in the report | Lean declarations | Reason |
|---|---|---|
| Mazur's theorem (interface used by the exponent-one results) | `back_dense` | M |
| Theorem E(i), unconditional form | `harm_equal` | M |
| Theorem E(iii), unconditional form | `harm_split_root`, `harm_meet_root`, `harm_count_root` | M |
| Theorem E(iv) | `harm_often` | M |
| Theorem C(a), s = 1 (remaining 2 of 26 declarations) | `ap_one`, `ap_flat` | M |
| Theorem C(b), C(c), s = 1 | `ap_rigidity`, `ap_split`, `ap_meet`, `ap_often` | M |
| Corollary C′, s = 1, budget form | `ap_budget` | M |
| Corollary C′, s = 1, budget form | `ClockBudget`, `clock_close` | F |

## Summary

- **Part I.** 95 declarations are released; their axioms are printed in the released project. 15 declarations are not released: 13 for reason M and 2 (`ClockBudget`, `clock_close`) for reason F.
- **Part II.** All 10 declarations are released.
- **Theorem E.** In the released sources Theorem E appears only in conditional form, with `BackDensity` as a hypothesis.
- **Theorem C.** Theorem C(b), C(c), two of the declarations of Theorem C(a) and the budget form of Corollary C′ have no released formal proof.
