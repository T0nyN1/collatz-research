# Collatz Research

Partial results on the Collatz problem, with proofs, Lean 4 formalizations, and reproducible computations. The original two preprints and their supplements are archived on [Zenodo](https://doi.org/10.5281/zenodo.25729305). Later notes are dated and tracked in this repository.

We use the shortcut map $T(2u)=u$ and $T(2u+1)=3u+2$. The Collatz conjecture remains open.

## Research notes

[Research notes index](notes/research-index.md). The notes record proved results, equivalent formulations, strict reductions, verified parts of open arguments, explicit obstructions, and finite computational evidence. Each note states the status of its claims and identifies relevant prior work.

The exact meeting certificates can be replayed with `python3 -B supplement/odd_prefix/check.py` and `python3 -B supplement/odd_prefix/extended.py`.

## Papers

| File | Title |
|---|---|
| `papers/paper2_cycle_spans.pdf` | Spans of positive Collatz cycles and structural constraints on a least counterexample |
| `papers/paper1_adjacent_orbits.pdf` | Adjacent Collatz Orbits and Progression Pairs: Subcritical Criteria and Finite-Clock Non-Meeting Bounds (technical report) |

**Spans of positive Collatz cycles.** For a cycle of T in the positive integers with minimal period p and q odd terms, with odd terms at times t_0 < ... < t_{q-1}, let S = (1/q)(max_i(q t_i - p i) - min_i(q t_i - p i)) be its discrepancy span. Every cycle not containing 1 satisfies qS >= p - 16, satisfies S > 99/50 if q <= 10^27, and hence satisfies S > log_2 3 - 16·10^(-27). If gcd(p,q) >= 3 then qS >= 2p + gcd(p,q). A second part records structural constraints on a least positive integer whose orbit does not reach 1. These are partial reductions: none of them closes a case of the conjecture, and no cycle is excluded. Results due to others are attributed in the text and are not claimed, among them the case gcd(p,q) >= 2, the first-fork sieve, and the explicit lower bound for p log 2 - q log 3 used in the proof (a consequence of known effective bounds).

**Adjacent Collatz orbits.** The report studies the T-orbits of the adjacent starting values 3n+1, 3n+2 and of pairs dn+x, d(n+p)+x from an arithmetic progression. Part I shows, adapting the density lemma of rStation working paper no. 212, that for 0 <= s <= 0.8406 a T-invariant f satisfies sum_n |f(3n+1) - f(3n+2)| (n+1)^(-s) < infinity if and only if f is constant on the positive integers, using an integer weight table modulo 3^11 checked by two independent exact computations; a Lean-checked table modulo 3^8 gives the exponent 801/1000. Part II gives explicit lower bounds for the number L_k(t) of n < 2^k whose progression pair has not met within t steps of two independent clocks: if 3^k p <= 4^k, then L_k(k) >= 2^k/(2 sqrt(3k+1)) for k >= 29. Stronger statements for the adjacent pair follow from rStation nos. 212 and 225 under Mazur's unrefereed predecessor-density theorem, and the exponents are not new. The report attributes each known part where it occurs.

## Contents

| Directory | Content |
|---|---|
| `papers/` | the two archived preprints (PDF) |
| `notes/` | subsequent dated proofs and research notes |
| `lean/` | the public Lean 4 projects; see `lean/README.md` and `lean/THEOREM_LIST_paper1.md` |
| `supplement/` | weight tables and checking programs, `convergents.py`, and the logs of the checks of the Lean projects; see `supplement/README.md` |

The public Lean projects for the two preprints use Lean v4.36.0 and Mathlib. They were compiled module by module, replayed with `leanchecker --fresh` (Lean's own kernel) and checked by the independent kernel implementation nanoda. The `lakefile.toml` files have not been tested with `lake`; each project's README gives the build commands that were used.

Some formal proofs of *Adjacent Collatz Orbits and Progression Pairs* depend on a Lean port of L. Mazur's formalization of the positive lower density of predecessors. That port is not redistributed here; `lean/THEOREM_LIST_paper1.md` lists the declarations that have no public formal proof.

## AI assistance

Anthropic's Claude models and OpenAI's Codex models assisted with the proofs, helped implement the code (the Lean formalization and the numerical checks), and drafted the manuscript.

## License

- Papers and notes (`papers/` and `notes/`) use Creative Commons Attribution 4.0 International (CC BY 4.0). See [LICENSE-papers](LICENSE-papers).
- Lean sources and programs use the [Apache License 2.0](LICENSE).
- Data files and logs in `supplement/`, and `supplement/paper1_adjacent_orbits/proposition_S1_gap.*`, use CC BY 4.0.

## Citation

Cite the original papers using the [Zenodo record](https://doi.org/10.5281/zenodo.25729305). For a later note, cite its title and the repository commit you used.
