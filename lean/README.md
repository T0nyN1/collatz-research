# Lean 4 sources

This directory holds the public Lean 4 sources for the two preprints in this record.

| directory | preprint | content |
|---|---|---|
| `paper2_cycle_spans/` | *Spans of positive Collatz cycles and structural constraints on a least counterexample* | Theorems A–D on cycle spans, the results of Section 8 and the declarations listed in Table 1 of the preprint. Entry module: `PublicRecord`. |
| `paper1_part1_adjacent_orbits/` | *Adjacent Collatz Orbits and Progression Pairs* (technical report), Part I | The depth-8 certificate (`Paper1.Exponent801`) and the conditional form of the exponent-one results (`Paper1.Conditional`). |
| `paper1_part2_finite_clocks/` | the same report, Part II | The finite-clock lower bounds (`Paper1B.Main`). |

`THEOREM_LIST_paper1.md` lists every result of the technical report that has a Lean counterpart. It records whether the formal proof is in this archive. Thirteen declarations are not included because their proofs use a Lean port of L. Mazur's formalization of positive lower density of predecessors. That port is not redistributed here; Mazur's sources are available from the author. Two more declarations are left out because they sit in the same file as those thirteen.

## Toolchain

- Lean `leanprover/lean4:v4.36.0`.
- Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`), pinned in each `lake-manifest.json`.
- No other dependency.

## How the sources were checked

Each project was compiled module by module with `lean`, in the order given in its README or `BUILD_ORDER.tsv`. The theorems used in the preprints depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. Each project was replayed with Lean's kernel checker (`leanchecker --fresh`) and checked by the independent kernel implementation nanoda.

A `lakefile.toml` is provided, but `lake build` was not run on these copies. Use the module-by-module commands in each README to reproduce the check exactly. Each project has a `SHA256SUMS` file.

The projects are pruned copies of larger research developments. Only `import` blocks were reduced, and the text of every declaration is unchanged. The `*_PATCHES.diff` and `*_PRUNE.json` files record each change. Comments mentioning labels such as `T274`, `T289` or `T307` are internal audit identifiers. "The snapshot" and `direct/report.md` refer to the authors' research notes, which are not part of this archive.

**Change after the checks.** After all the checks described in the project READMEs, the comments and doc comments of `Collatz/Basic/Defs.lean`, which were in Chinese, were translated into English. Its code is unchanged: with comments removed, the file is identical to the checked one, and compiling both versions gives the same kernel type and value for each of its 47 declarations. `SHA256SUMS` lists the translated file. The same file is in all three projects.

## License

Apache License 2.0 (see `LICENSE`). The preprints themselves are under CC BY 4.0.
