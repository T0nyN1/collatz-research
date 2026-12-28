# Verification logs

Raw outputs of the checks of the released Lean projects in `lean-sources.zip`.

| Directory | Project in `lean-sources.zip` |
|---|---|
| `paper2_cycle_spans/` | `paper2_cycle_spans/` |
| `paper1_released_projects/` | `paper1_part1_adjacent_orbits/` and `paper1_part2_finite_clocks/` |

Each directory contains:

- `build/`: module-by-module compilation logs;
- `audit/`: `#print axioms` output for the target theorems (only `propext`, `Classical.choice`, `Quot.sound`);
- `leanchecker/`: replay with `leanchecker --fresh` (Lean's own kernel);
- `nanoda/`: checks by the independent kernel implementation nanoda;
- `hashes/`: statement hashes comparing the released (pruned) projects with the audited projects they were cut from;
- `forbidden_scan*`: scans confirming that no file of the port of Mazur's formalization is present.

The logs were produced by the audit and are unedited except for paths and one redaction. In `paper2_cycle_spans/forbidden_supplement.txt`, a grep over the audited snapshot printed 22 source lines from files of the port of Mazur's formalization; those lines are replaced by `[source line omitted …]`, keeping file names and line numbers. Paths: local directory prefixes were replaced by `<project>/`, `<elan>/`, `<home>/` and `<tmp>`. Directory and module names such as `T221`, `T234`, `T274`, `T289` and `T307` are internal task labels of the audit, and `Publication_Review/` is the internal working directory in which it ran. The audited projects themselves are not part of this record; module names that refer to them appear in the logs only as names.
