# Paper 1, Part II — public Lean project

Lean 4 sources for the Part II statements (finite clocks) of *Adjacent Collatz Orbits and Progression Pairs*. This copy was prepared on 2026-12-28 (task T307) from the internal minimal project.

Toolchain: Lean `v4.36.0` (`lean-toolchain`). Only dependency: Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lakefile.toml`, `lake-manifest.json`).

Nothing here proves the Collatz conjecture. The results are unconditional lower bounds for finite clocks, plus necessary conditions on a clock table that is assumed to pass.

## Target

`Paper1B.Main` imports the modules of the seven headline declarations (namespace `Coverage.Shade`) and prints their axioms. The seven are `affine_wide`, `ahead_lower`, `span_lower`, `span_sparse`, `span_count`, `span_harm` and `span_necessary`.

Its import closure also contains the supporting declarations used in the paper:
- `affine_lower`;
- `clock_peel`;
- `Coverage.Sep.measure`, the irrationality-measure bound.

`Paper1B/Main.lean` is byte-identical to the internal wrapper. Its doc comment mentions the open condition `ClockBudget`. That definition lives in `Coverage/ApBudget.lean`, which is **not** part of this copy; no declaration here uses it.

## Relation to the internal minimal project

In the internal project, the import closure of `Paper1B.Main` also reaches a formalization of an external positive-lower-density theorem. That formalization is not distributed. The shortest import chain is:

`AffineWide ← AffineLower ← ClockLower ← ClockPeel ← ClockPush ← ClockFlip ← ApBudget ← HarmCount ← HarmMeetRoot ←` (the interface module that imports the excluded formalization)

A declaration-level dependency analysis on the internal build showed that none of the ten declarations above uses it: their type and proof-term closures contain no constant from it. This copy therefore keeps all ten. Only import lines were changed.

**Change after the checks.** After all the checks described here, the comments and doc comments of `Collatz/Basic/Defs.lean`, which were in Chinese, were translated into English. Its code is unchanged: with comments removed, the file is identical to the checked one, and compiling both versions gives the same kernel type and value for each of its 47 declarations. `SHA256SUMS` lists the translated file.

208 `.lean` files in total:
- **193 files are byte-identical** to the internal project.
- **15 files differ only in their import block.**
  - 6 files had an import removed: `AffineLower`, `ApClock`, `ClockFlip`, `ClockRootScale`, `HarmCount`, `SpanRoot`. Each removed import led towards the excluded formalization; the imports the file still needs were added.
  - 9 files only gained imports, because a pruned chain no longer provides them transitively: `AffineTotal`, `ClockPush`, `ClockSafe`, `ClockSum`, `ClockTariff`, `SpanHarm`, `SpanSparse`, `StopSeed`, `Transfer`.
  - Each of the 15 files carries one comment line `-- T307 (public copy): …`.

No declaration was changed. See `T307_PATCHES.diff`. Removing imports changes the environment that tactics see. It can therefore change proof terms, but not statements; see the audit below.

## Building

`lake build` is expected to work but was **not** used for the audit. The audit compiled module by module with the plain `lean` binary, as follows.

1. Get Mathlib `fc4f59e5` built for Lean v4.36.0.
2. Set `LEAN_PATH`:

   ```sh
   OUT=.lake/build/lib/lean     # output directory for this project
   PKG=/path/to/.lake/packages  # Mathlib and its dependencies, built
   export LEAN_PATH="$OUT:$PKG/mathlib/.lake/build/lib/lean:$PKG/batteries/.lake/build/lib/lean:$PKG/Qq/.lake/build/lib/lean:$PKG/aesop/.lake/build/lib/lean:$PKG/proofwidgets/.lake/build/lib/lean:$PKG/importGraph/.lake/build/lib/lean:$PKG/LeanSearchClient/.lake/build/lib/lean:$PKG/plausible/.lake/build/lib/lean:$PKG/Cli/.lake/build/lib/lean"
   ```

3. Compile every module in the order of `BUILD_ORDER.tsv` (module, file, options):

   ```sh
   grep -v '^#' BUILD_ORDER.tsv | while IFS=$'\t' read -r mod src opts; do
     rel="${mod//.//}"; mkdir -p "$OUT/$(dirname "$rel")"
     lean -j1 $opts -R . -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean" "$src" || { echo "FAIL $mod"; break; }
   done
   ```

   For example, the first and the last commands are:

   ```sh
   lean -j1 -DautoImplicit=false -R . -o "$OUT/Coverage/Life.olean" -i "$OUT/Coverage/Life.ilean" Coverage/Life.lean
   lean -j1 -DautoImplicit=false -R . -o "$OUT/Paper1B/Main.olean" -i "$OUT/Paper1B/Main.ilean" Paper1B/Main.lean
   ```

   The options per module (the `leanOptions` of `lakefile.toml`) are:
   - `Coverage.*` and `Paper1B.*`: `-DautoImplicit=false`;
   - `Collatz.*`: `-Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -DautoImplicit=false -DmaxSynthPendingDepth=3`;
   - the other base modules: none.

## Audit results (2026-12-28, UTC)

All runs used `nice -n 19`, a single thread, and no other Lean process on the machine.

- **Compile from scratch:** 208/208 modules, 0 failures, 19:42:50–19:54:05. The per-module times add up to 643.2 s.
  - No `sorry`.
  - Warnings come only from linters: `Coverage/Tree.lean` (2) and `Coverage/ShadeBoth.lean` (6). They are identical to the internal build.
- **Forbidden constructs:** none in code (same scan as Part I).
- **Full-text search** for the name of the external theorem's author, for its upstream library names, and for the excluded directory and its licence files: no hits.
- **Axioms (`#print axioms`):** all ten declarations above use exactly `propext`, `Classical.choice`, `Quot.sound`. Axioms and statements (pretty-printed type and type hash) are identical to those in the internal build.
- **Constant hashes:** 2423 project constants; their type hashes are identical to the internal build.
  - The proof term of `Coverage.Pay.travel` differs.
  - Its auxiliary lemma `Coverage.Pay.travel._proof_1_7` is numbered `_proof_1_5` here, with the same type and value hash.
- **leanchecker** (`--fresh`, Lean v4.36.0) on `Paper1B.Main`: accepted (rc 0), 20:02:58–20:11:25 UTC, 507.5 s.
- **nanoda 0.4.17** on a `lean4export` 3.1.0 export of the ten declarations: export 205,170,389 bytes (sha256 `74a1fc3c…79c24560`); 32,296 declarations checked with no errors, 15.7 s (20:12:48–20:13:15 UTC). The ten statements printed by nanoda are identical to those printed for the internal audit.

What these checks show and what they do not:
- A successful compile and kernel replay show that the statements are proved in Lean from the three standard axioms.
- They do not show that the statements say what the paper says. The paper-to-Lean correspondence is a separate, human-checked mapping.

## Files

- `SHA256SUMS`: checksums of every file in this directory except itself; check with `shasum -a 256 -c SHA256SUMS`.
- `T307_PATCHES.diff`: the import-block changes.
- `BUILD_ORDER.tsv`: compile order and options.
