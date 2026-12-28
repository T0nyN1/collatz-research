# PublicRecord — minimal Lean project for the public record

Lean sources for *Spans of positive Collatz cycles and structural constraints on a least
counterexample* (`paper2_cycle_spans.pdf`): the cycle-span lower bounds, the first-branch sieve,
and the declarations behind the results of its Section 8. Section numbers "report §7–§17" below
refer to the internal research report from which the paper was written; the report is not part
of this record.

Extracted on 2026-12-28 (UTC) by the T289 formal audit from the read-only research snapshot
`snapshot_direct_20261228T1539Z`.

* Lean `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
* Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`), pinned in `lake-manifest.json`
  together with its own dependencies (batteries `b4b25a38`, aesop `66ff77cf`, Qq `ff055a2f`,
  proofwidgets `2f0f3520`, plausible `054b228c`, LeanSearchClient `4fb58e74`,
  importGraph `8370c640`, Cli `50810f72`). No other dependency.
* 610 modules: 14 wrappers (`PublicRecord`, `PublicRecord.Cycles`, `PublicRecord.Fork`,
  `PublicRecord.S07` … `PublicRecord.S17`); 585 `Coverage.*`; 11 modules of the project's shared
  base library (`Collatz.Basic.Defs`, `InverseBudget`, `InverseBarrier`, `InverseOpt`,
  `Comparator`, six `FirstMerge.*`).
* **No file of the Lean port of Lech Mazur's sources** (`Predecessors/`, `Erdos1135.*`,
  `CollatzPredecessorDensity`, `FormalConjectures.*`) and **no `Coverage.BackDense`,
  `Coverage.EndPin` (where `BackDensity` is defined), `Coverage.End*` or `Coverage.Harm*`** is
  included or needed.

## Targets

| wrapper | content | declarations |
|---|---|---|
| `PublicRecord.Cycles` | `arc_remove`, `sid_remove`, `vale_separation`, `cross_remove`, `cross_strict` | 5 |
| `PublicRecord.Fork` | `fork_drop`, `least_fork` (report §1.1) | 2 |
| `PublicRecord.S07` | report §7; audits ShiftVisitClosed, FourVisitClosed | 14 |
| `PublicRecord.S08` | report §8; audits LowRank, LowLap, LowDoor, Third, ThirdSpan, Trio, TrioPath, TrioMix, TrioClose, Range, RangeExit, TightSignal, RingNine, Eleven, AnchorFour, ExtFour | 173 |
| `PublicRecord.S09` | report §9; audits PeakLab, Spur | 38 |
| `PublicRecord.S10` | report §10; audit Alt | 12 |
| `PublicRecord.S11` | report §11; audits Roll, Seven, Rim, FlowDeck | 89 |
| `PublicRecord.S12` | report §12; audit Turn | 14 |
| `PublicRecord.S13` | report §13; audits Yard, Swing, Span | 52 |
| `PublicRecord.S14` | report §14; audit Pulse | 22 |
| `PublicRecord.S15` | report §15; audits Meter, MeterFlow, Peel, Flame, Torch, RatioDeck | 67 |
| `PublicRecord.S16` | report §16; audits Flank, Border, Contact, PeakSide | 49 |
| `PublicRecord.S17` | report §17; audits Recut, Blaze, Pivot, Hinge | 44 |

Each wrapper only imports the modules and runs `#print axioms` for each declaration; it adds no
declarations. The pretty-printed statements of all checked declarations are in
`supplement.zip`, file `verification_logs/paper2_cycle_spans/nanoda/statements_pp_public_record.txt`;
Table 1 of the paper maps its results to Lean declarations. The audit's own mapping files
(`theorem_mapping.md`, `theorem_mapping_batch2.md`) are internal and not part of this record. A
statement that compiles is not thereby the statement the paper intends; the statements behind
Propositions 8.3, 8.9 and 8.10 of the paper were spot-checked against it. None of
these results proves the Collatz conjecture.

Not included: some results of the internal report that are not used in the paper (for example the
nodes first closed in the audit file `RearmClosed`) were not in the audit's assignment.

## What was changed relative to the snapshot

**Change after the checks.** After all the checks described here, the comments and doc comments of `Collatz/Basic/Defs.lean`, which were in Chinese, were translated into English. Its code is unchanged: with comments removed, the file is identical to the checked one, and compiling both versions gives the same kernel type and value for each of its 47 declarations. `SHA256SUMS` lists the translated file.

* Of the 610 files, 14 are the wrappers written by the audit. Of the other 596, 574 are
  byte-identical to the snapshot (or, for the shared base library, to the upstream files the
  snapshot's `lake-manifest.json` points to) and **22 differ only in their `import` block**.
  `SHA256SUMS` lists the files as shipped.
* In the snapshot, import chains reach `Coverage.BackDense` and the Mazur port (e.g.
  `Coverage.AffineSlope → AffineFare → ClockFlip → ApBudget → HarmCount → HarmMeetRoot →
  BackDense`) although no declaration used by the targets lives there. The audit computed, from
  the declaration-level dependency graph, the modules the 581 target declarations actually need
  (596) and rewrote the `import` lines of 22 files so that each imports exactly the needed modules
  it previously reached transitively. Twelve files lose an import (`AffineSlope −AffineFare`,
  `After −MarkBudget`, `ElevenCap −LiftUniform`, `Forward −Lift`, `Layer −Return`,
  `MarkFare −MarkTop`, `MarkScale −MarkCost`, `Relative −OptimalK`,
  `TrioFlowAdjGain −TrioFlowBound`, `TrioFlowDelay −TrioFlowBound`,
  `TrioStackRows −TrioStackWidth`, `FirstMerge.Branch −Drift`); the other ten only gain imports
  that were previously transitive. Every changed file carries a comment line
  `-- T289 (audit copy): import block pruned; removed: …` (empty list = only additions). The full
  diff is `T289_PATCHES.diff`; `T289_PRUNE.json` is the machine record.
* **No declaration text was changed.** Tactics search what is in scope, so a smaller import set
  can produce a different proof term for the same statement; see "Audit result" for the exact
  comparison with the byte-identical build.

## Reproduce

Standard (needs network for Mathlib's cache):

```
lake exe cache get
lake build PublicRecord
lake env leanchecker --fresh PublicRecord      # optional kernel replay
```

The audit did **not** run `lake` (its rules forbid it), so `lakefile.toml` mirrors the original
lakefiles' `leanOptions` but was not itself exercised. What the audit ran (no network; Mathlib
`.olean` files from an existing checkout of the same commit, used read-only through `LEAN_PATH`;
one module at a time, single-threaded, in topological order), per module `M` with source
`M.lean` (dots → `/`):

```
cd <this directory> && LEAN_PATH=<out>:<mathlib>/.lake/build/lib/lean:<batteries>/.lake/build/lib/lean:\
<Qq>/.lake/build/lib/lean:<aesop>/.lake/build/lib/lean:<proofwidgets>/.lake/build/lib/lean:\
<importGraph>/.lake/build/lib/lean:<LeanSearchClient>/.lake/build/lib/lean:\
<plausible>/.lake/build/lib/lean:<Cli>/.lake/build/lib/lean \
  nice -n 19 lean -j1 <options> -R . -o <out>/M.olean -i <out>/M.ilean M.lean
```

with `<options>`:

| modules | options |
|---|---|
| `Coverage.*`, `PublicRecord*` | `-DautoImplicit=false` |
| `Collatz.*` | `-Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -DautoImplicit=false -DmaxSynthPendingDepth=3` |
| `InverseBudget`, `InverseBarrier`, `InverseOpt`, `Comparator`, `FirstMerge.*` | none |

Then, from this directory (so that elan selects the 4.36.0 toolchain), `leanchecker --fresh
PublicRecord` with the same `LEAN_PATH` plus `<toolchain>/lib/lean`.

Pitfalls: run `leanchecker` from a directory with this `lean-toolchain` (or put the 4.36.0 `bin`
first on `PATH`), otherwise elan's default toolchain is used and the `.olean` headers are
rejected; Lean searches `LEAN_PATH` per top-level module name, so all `Coverage.*` outputs must
live under one root.

## Audit result (2026-12-28 UTC)

* Compile from scratch: 610 modules, 0 failures, 0 `sorry`, 17:47:11–18:15:32 and
  18:15:47–18:22:49 (two batches), 2030.8 s of compile time; 4 warnings (`Coverage.Tree` line 86: two linter hints about
  `<;>`; `Coverage.LiftStrike`: unused variable names `hx`, `hu`).
* `#print axioms` for all 581 target declarations: subsets of `[propext, Classical.choice,
  Quot.sound]`, identical to the byte-identical snapshot build: 472 use all three (the 7
  cycle/fork theorems and 465 others), 81 use `propext, Quot.sound`, 23 use `propext` only, 5 use
  none.
* Statement hashes (`Expr.hash` of the type): all 581 equal the values stored in the snapshot's
  `proofgraph/graph.json`. Comparing every project constant with the byte-identical build: all
  user-named declarations have the same type; the proof terms of 11 theorems differ
  (`Coverage.Direct.sid_between`, `sid_column_of`, `vale_cubic`, `vale_shape`, `vale_sign_of`,
  `eleven_short_of`, `Coverage.Pay.travel`, `Coverage.CoprimeAttack.Fourth.choose_stage`,
  `Fourth.four_data_of`, `Coverage.CoprimeAttack.Trio.trio_cubic`,
  `Coverage.RayAttack.Large.impossible`), together with the numbering of their compiler-generated
  `_proof_1_k` lemmas, because tactics found different instances or lemmas in the smaller import
  scope.
* `leanchecker --fresh PublicRecord`: replays everything imported, Mathlib included,
  from an empty environment: exit 0, 18:24:22–18:34:43, 621.2 s.
* nanoda 0.4.17 (independent kernel): on a `lean4export` 3.1.0 export of the
  closure of all 581 target declarations: "Checked 36976 declarations with no errors", 184.2 s;
  its printed statements are identical to those of the byte-identical snapshot build.
* Forbidden constructs (`sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`,
  `extern`, `unsafe`, `partial def`, `debug.*` options, `macro`/`syntax`/`elab`, `#eval`, …):
  none in any of the 610 files.

Details are in the audit report, which is internal and not part of this record; the logs of these
checks are in `supplement.zip` (`verification_logs/paper2_cycle_spans/`).

## Licence

The project's own Lean files are released under the Apache License 2.0; see `../LICENSE`. The
dependencies (Lean, Mathlib and its dependencies) are not included and keep their own licences. No
third-party source file is included.
