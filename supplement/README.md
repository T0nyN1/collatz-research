# Supplement

Programs, data and check logs for the two preprints in the record doi:10.5281/zenodo.25729305.

| Directory | Content |
|---|---|
| `paper2_cycle_spans/` | `convergents.py`: independent check of the finite computations in the proofs of Theorems 4.2 and 5.1 of `paper2_cycle_spans.pdf` (Python standard library only) |
| `paper1_adjacent_orbits/` | the decoded depth-8 weight table modulo 3^8 with its checksum, extraction program and checker; `depth11/`: the depth-11 weight table modulo 3^11 with its specification, the program that produced it and two independent checking programs; `round2_checks/`: further verification scripts with their outputs; `proposition_S1_gap.tex`/`.pdf`: the statement on gaps between powers removed from Appendix C of `paper1_adjacent_orbits.pdf`, with its proof |
| `verification_logs/` | logs of the checks of the released Lean projects; see `verification_logs/README.md` |

All programs are single-threaded. Other programs used for the computations reported in *Adjacent Collatz Orbits and Progression Pairs* are not part of this record.

## License

The programs are released under the Apache License 2.0 (`LICENSE`). The data files, the logs and `proposition_S1_gap.tex`/`.pdf` are released under the Creative Commons Attribution 4.0 International licence (CC BY 4.0).
