# Paper 1, Part I — public Lean project

Lean 4 sources for the Part I statements of *Adjacent Collatz Orbits and Progression Pairs*. This copy was prepared on 2026-12-28 (task T307) from the internal minimal project.

Toolchain: Lean `v4.36.0` (`lean-toolchain`). Only dependency: Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lakefile.toml`, `lake-manifest.json`).

Nothing here proves the Collatz conjecture. The headline results are equivalences or conditional statements. `SparseJoins` is an open condition; it is defined, never assumed or proved.

## Targets

| Target | Contents (namespace `Coverage.Shade`) |
|---|---|
| `Paper1.Exponent801` | The exponent 0.801 criteria: `shade_equal`, `shade_split_root`, `shade_meet_root`, `shade_many`, `shade_count_root`, with all supporting lemmas (`shade_*`, `defect_*`, `tint_*`, `split_unjoined`, `comes_kept`, `Preserved.steady`, `FirstMerge.short_of_all`, `FirstMerge.ordinary_of_short`). |
| `Paper1.Conditional` | See below. |

`Paper1.Conditional` contains three groups of results:
- the exponent-1 endpoint results `end_*`, `Preserved.basic`, `Preserved.unit`;
- the conditional forms `end_pin`, `end_equal`, `end_split_root`, `end_meet_root`, which take `BackDensity` (defined in `Coverage/EndPin.lean`) as an explicit hypothesis;
- the counting lemmas `harm_prefix`, `harm_count`, `harm_ring`, and the auxiliary progression lemmas `ap_pick` … `ap_shift`, `late`, `late_mono`, `ap_clock`.

Both wrappers add no declarations; they only import modules and run `#print axioms`.

### Not included

This copy contains no proof of `BackDensity`. That proof uses a formalization of an external positive-lower-density theorem, which is not distributed. The results built on it are therefore absent:
- `back_dense`;
- the unconditional exponent-1 results `harm_equal`, `harm_split_root`, `harm_meet_root`, `harm_count_root`, `harm_often`;
- the progression results `ap_one`, `ap_flat`, `ap_rigidity`, `ap_split`, `ap_meet`, `ap_often`, `ap_budget`;
- `ClockBudget` and `clock_close`. These two do not use the external theorem, but they share the file `ApBudget.lean` with `ap_budget`.

## Relation to the internal minimal project

**Change after the checks.** After all the checks described here, the comments and doc comments of `Collatz/Basic/Defs.lean`, which were in Chinese, were translated into English. Its code is unchanged: with comments removed, the file is identical to the checked one, and compiling both versions gives the same kernel type and value for each of its 47 declarations. `SHA256SUMS` lists the translated file.

123 `.lean` files in total:
- **118 files are byte-identical.** This includes every module in the import closure of `Paper1.Exponent801`.
- **3 files differ only in their import block.** These are `Coverage/ApPick.lean`, `Coverage/ApClock.lean` and `Coverage/HarmCount.lean`. In each:
  - one import was removed, leading towards the excluded formalization;
  - the imports the file still needs were added;
  - one comment line `-- T307 (public copy): …` was added.

  No declaration was changed. See `T307_PATCHES.diff`.
- **`Paper1/Exponent801.lean`**: same imports and `#print axioms` lines as the internal wrapper. Only its doc comment was rewritten.
- **`Paper1/Conditional.lean`** is new.

Which files to keep was decided by a declaration-level dependency analysis. Removing imports changes the environment that tactics see. It can therefore change proof terms, but not statements; see the audit below.

## Building

`lake build` is expected to work but was **not** used for the audit. The audit compiled module by module with the plain `lean` binary, as follows.

1. Get Mathlib `fc4f59e5` built for Lean v4.36.0, for example through `lake exe cache get` in any project that pins this commit.
2. Set `LEAN_PATH` to the output directory followed by the Mathlib package library directories:

   ```sh
   OUT=.lake/build/lib/lean     # output directory for this project
   PKG=/path/to/.lake/packages  # Mathlib and its dependencies, built
   export LEAN_PATH="$OUT:$PKG/mathlib/.lake/build/lib/lean:$PKG/batteries/.lake/build/lib/lean:$PKG/Qq/.lake/build/lib/lean:$PKG/aesop/.lake/build/lib/lean:$PKG/proofwidgets/.lake/build/lib/lean:$PKG/importGraph/.lake/build/lib/lean:$PKG/LeanSearchClient/.lake/build/lib/lean:$PKG/plausible/.lake/build/lib/lean:$PKG/Cli/.lake/build/lib/lean"
   ```

3. Compile every module in the order of `BUILD_ORDER.tsv`. Each line gives the module, its file and its options:

   ```sh
   grep -v '^#' BUILD_ORDER.tsv | while IFS=$'\t' read -r mod src opts; do
     rel="${mod//.//}"; mkdir -p "$OUT/$(dirname "$rel")"
     lean -j1 $opts -R . -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean" "$src" || { echo "FAIL $mod"; break; }
   done
   ```

   For example, the first command and the commands for the two wrappers are:

   ```sh
   lean -j1 -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -DautoImplicit=false -DmaxSynthPendingDepth=3 -R . -o "$OUT/Collatz/Basic/Defs.olean" -i "$OUT/Collatz/Basic/Defs.ilean" Collatz/Basic/Defs.lean
   lean -j1 -DautoImplicit=false -R . -o "$OUT/Paper1/Exponent801.olean" -i "$OUT/Paper1/Exponent801.ilean" Paper1/Exponent801.lean
   lean -j1 -DautoImplicit=false -R . -o "$OUT/Paper1/Conditional.olean" -i "$OUT/Paper1/Conditional.ilean" Paper1/Conditional.lean
   ```

   The options are the `leanOptions` of `lakefile.toml`:
   - `Coverage.*` and `Paper1.*`: `-DautoImplicit=false`;
   - `Collatz.*`: the four options shown above;
   - the other base modules: none.

## Audit results (2026-12-28, UTC)

All runs used `nice -n 19`, a single thread, and no other Lean process on the machine.

- **Compile from scratch:** 123/123 modules, 0 failures, 19:36:17–19:42:40. The per-module times add up to 363.8 s.
  - No `sorry`.
  - Warnings come only from linters: `Coverage/Tree.lean` (2) and `Coverage/ShadeBoth.lean` (6, all about `<;>`). They are identical to the internal build.
- **Forbidden constructs:** none in code. The scan looked for `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`, `ofReduceBool`, and so on.
- **Full-text search** for the name of the external theorem's author, for its upstream library names, and for the excluded directory and its licence files: no hits.
- **Axioms (`#print axioms`)** for all 95 Part I declarations kept here:
  - 89 use `propext`, `Classical.choice`, `Quot.sound`;
  - 4 use `propext`, `Quot.sound`;
  - 2 use `propext`.

  The axiom lists and the statements (pretty-printed type and type hash) are identical to those in the internal build.
- **Constant hashes:** 1386 project constants, all present in the internal build, with identical type hashes. The proof terms (value hashes) of 3 theorems differ: `ap_base_of`, `ap_raise_of`, `ap_spin_of`. Their files are byte-identical; the change comes from the smaller import environment.
- **leanchecker** (`--fresh`, Lean v4.36.0) on an aggregator module importing both targets: accepted (rc 0), 19:56:27–20:02:58 UTC, 390.4 s.
- **nanoda 0.4.17** on a `lean4export` 3.1.0 export of the 95 declarations: export 103,347,752 bytes (sha256 `7b280864…99a5b7f8`); 22,549 declarations checked with no errors, 18.6 s (20:12:23–20:12:48 UTC). Of the 95 statements printed by nanoda, 15 also occur in the nanoda output of the internal audit: 14 are identical and `end_full` differs only in the name of a bound variable (`i` versus `n`; alpha-equivalent). Lean prints `n` and the same type hash in both environments.

What these checks show and what they do not:
- A successful compile and kernel replay show that the statements are proved in Lean from the three standard axioms.
- They do not show that the statements say what the paper says. The paper-to-Lean correspondence is a separate, human-checked mapping.

## Files

- `SHA256SUMS`: checksums of every file in this directory except itself; check with `shasum -a 256 -c SHA256SUMS`.
- `T307_PATCHES.diff`: the import-block changes.
- `BUILD_ORDER.tsv`: compile order and options.
