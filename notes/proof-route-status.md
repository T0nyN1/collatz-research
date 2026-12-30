# Proof routes and the missing universal statements

Research note, 2026-12-30 UTC. This note records where each route of this investigation stands and states the universal assertion each route still lacks. The Collatz conjecture remains open. We use the shortcut map $T(2u)=u$, $T(2u+1)=3u+2$, its iterates $F_i=T^i$ with $F_0$ the identity, and the odd-input count $o_i(y)$ over clocks $0,\ldots,i-1$. Write $a\sim b$ when $F_i(a)=F_j(b)$ for some independently chosen $i,j\ge0$. If the conjecture fails, let $x$ be the least positive start whose orbit never reaches $1$.

Labels: *public Lean* means a declaration in the `lean/` folder of this repository; *internal Lean* means a kernel-replayed declaration in the separate research project, whose sources are not in this repository; *open* means no proof is known to us.

## 1. The two branches

Every positive orbit either repeats or visits each finite set only finitely often. Ordinary convergence holds if and only if both of the following hold (public Lean, [`RayRoot`](../lean/paper2_cycle_spans/Coverage/RayRoot.lean), with the criterion in [`Relative`](../lean/paper2_cycle_spans/Coverage/Relative.lean)):

- **No other cycle.** Every positive start with a positive return reaches $1$.
- **Defeat.** Every $x>0$ has some $a$ with $F_i(x)=F_j(a)$ and $3^{o_j(a)}/2^j>3^{o_i(x)}/2^i$.

A proof of one branch leaves the other open. The routes below, if completed, would cover both branches at once, because they argue from a least counterexample without assuming whether its orbit repeats.

## 2. Route A: well-founded descent from a least counterexample

**Established.**

- $x>1$, $x\equiv3\pmod4$, $x\not\equiv2\pmod3$, and $x\ge196608$ (public Lean, [`least_candidate`](../lean/paper2_cycle_spans/FirstMerge/Goal.lean), [`LowCheck`](../lean/paper2_cycle_spans/Coverage/LowCheck.lean)).
- Actual contacts between the class of $x$ and starts that reach $1$ exist. For each $\delta\in\{0,1,2\}$, the lexicographic minimum of $(o_t(g)+\delta\,\mathbf 1_{g\ne v},\,t,\,v)$ over actual $H$-contacts, $H(v)=(9v+2,v)$, has $4\mid v$ or $v\bmod16\in\{1,5,13\}$ (internal Lean; see [reductions and obstructions](reductions-and-obstructions.md)).
- Further residue classes are excluded in [least-counterexample exclusions](least-counterexample-exclusions.md).
- A replacement of the minimal contact counts as a strict descent when the replacement contact is actual on both sides, its good end reaches $1$ along the old tail, and its rank is smaller in the first coordinate that changes (internal Lean).

**Missing statement.** Fixed weights and one transfer rule $f$ such that, for every least counterexample $x$ and every admissible minimal contact $s$, $f(x,s)$ is either a contradiction or an actual contact of strictly smaller rank. The rule must preserve the hitting time of the good end and keep the two meeting clocks independent. If it passes through steps without savings, it needs a proof that such steps terminate.

**Known obstacles.** The exact inverse of the $H$-embedding returns to the same state without savings. Several results give success along infinitely many constructed parameters. The descent needs success at every parameter that a least counterexample can produce, and this gap in the quantifiers is open.

## 3. Route B: a smaller source for the least counterexample

**Established.**

- If $x=3^Ru>1$, $3^j\mid4^Ru+1$ and $2^{j+1}4^R<3^{R+j}$, then some $0<a<x$ has $F_t(x)=F_s(a)$ with $2^t\le4(x+1)$ and $s\le t+j+2R+1$ (public Lean, [`ForkDrop`](../lean/paper2_cycle_spans/Coverage/ForkDrop.lean); this first-fork sieve is known and is attributed in Remark 8.2 of the [cycle-span preprint](../papers/paper2_cycle_spans.pdf)). For the least counterexample, every parameter triple satisfying the two divisibility conditions therefore violates the size condition.
- Adjacent contacts: the pair $(2x-1,2x)$ gives an actual adjacent contact. Let $L$ be the least time of an $H$-contact. An adjacent contact $(b-1,b)$ at time $t$ with $12\nmid b$ has $t\ge L$ (public Lean, [`BorderTwelve`](../lean/paper2_cycle_spans/Coverage/BorderTwelve.lean)). A shorter adjacent contact reduces to explicit forms $(2^sd-1,2^sd)$ (public Lean, [`RecutStop`](../lean/paper2_cycle_spans/Coverage/RecutStop.lean)).
- Bounded-budget meetings along an odd prefix reduce to a finite search ([odd-prefix meetings](odd-prefix-meetings.md), [meeting extensions](meeting-extensions.md)).

**Missing statement.** For every least counterexample $x$, some $0<a<x$ with $F_i(x)=F_j(a)$. In the adjacent formulation, an adjacent contact strictly earlier than $L$ for every $x$ together with exhaustion of the residual forms $(2^sd-1,2^sd)$, or a separate treatment of the case where no such contact exists. For $12\mid b$ no comparison with $L$ is known in either orientation.

**Known obstacles.** No fixed budget of odd steps suffices. For each $R$ there are arbitrarily large starts $x$ such that some $0<a<x$ has $F_{3R+15}(a)=F_4(x)$, while every $a<x$ with $F_s(a)=F_4(x)$ uses at least $R+4$ odd inputs (public Lean, [`four_family`](../lean/paper2_cycle_spans/Coverage/FourFamily.lean)). The values $7,11,17,26,13,20$, the first six terms of the orbit of $7$, are visited by no smaller positive start at any time (internal Lean). So the divisibility and size conditions of `ForkDrop` cannot simply be dropped: a smaller start need not meet the orbit at clocks $0$ to $5$.

## 4. Route C: inverse weights and analytic rigidity

**Established.** A pointwise least inverse weight exists on positive odd integers prime to three, with an exact integer recurrence and a finite bound on its total loss ([finite inverse weights](finite-inverse-weights.md)). The construction uses known lower bounds for predecessor densities, as stated in that note. A Boolean label with $f(2n)=f(n)$ that fails $f(Tn)=f(n)$ at a single site can keep its variance bounded below, given Mazur's predecessor-density theorem ([reductions and obstructions](reductions-and-obstructions.md)).

**Missing statement.** A pointwise estimate that rules out one escaping orbit. The conditional peak criterion of [finite inverse weights](finite-inverse-weights.md) states one such set of hypotheses; its uniform bounds at high turns and first crossings are open. A variance formulation (the variance of the non-convergence label tends to $0$ along some sequence) is equivalent to the conjecture, given Mazur's unrefereed predecessor-density theorem (internal Lean).

**Known obstacles.** Lower-density and almost-all statements leave an exceptional set, and nothing so far prevents that set from containing a given counterexample. The single-site example shows that a rigidity argument must use individual edges of the map, not only averages.

## 5. Cycles

For a nontrivial cycle with minimal period $p$, $q$ odd terms, span $S$ and $g=\gcd(p,q)$, the [cycle-span preprint](../papers/paper2_cycle_spans.pdf) proves $qS\ge p-16$, $S>99/50$ when $q\le10^{27}$, and $qS\ge2p+g$ when $g\ge3$. The case $g\ge2$ giving $qS\ge2p$ is due to others and is attributed there. Open cases: coprime cycles of large span, the equality case $qS=2p$ and wider spans when $g=2$, and spans beyond $2p+g$ when $g\ge3$. The bound for $q\le10^{27}$ does not exclude cycles by itself.

## 6. Alternative closures in the research graph

The research graph lists nine alternative sets of premises, each with a kernel-checked implication to the conjecture; each of these root theorems is in fact an equivalence. Every premise is open.

| Premise | Content, informally | Implication |
| --- | --- | --- |
| Thin | a uniform bound on the number of starts in each inverse layer | public Lean, [`Limit`](../lean/paper2_cycle_spans/Coverage/Limit.lean) |
| No other cycle and Defeat | the two branches of Section 1 | public Lean, `RayRoot` |
| AllDefeated | every start $\equiv11,17\pmod{18}$ has a merging source with fewer odd steps and no lower final mark | internal Lean |
| EveryRace | a competing prefix for every target start, within height and dyadic tolerances | internal Lean |
| EverySide | arbitrarily late meetings across sides with a mark comparison | internal Lean |
| NoGapped and EveryDigit | no unbounded double gaps, and termination of a two-rule digit process | internal Lean |
| SparseJoins | $O(2^{4k/5})$ pairs $(3n+1,3n+2)$ with $n<2^k$ that never meet, uniformly in $k$ | public Lean, [`ShadeCountRoot`](../lean/paper1_part2_finite_clocks/Coverage/ShadeCountRoot.lean) |
| ClockBudget | a progression with summable proportions of unmerged pairs | internal Lean; uses Mazur's unrefereed predecessor-density theorem |
| PrefixLoss | fewer tail functions than affine branches at some dyadic level | internal Lean; uses Mazur's unrefereed predecessor-density theorem |

## Summary

Each route ends in one statement quantified over all integers or all minimal states. The established results exclude residue classes, constructed infinite families, or prescribed paths. None supplies a mechanism that forces progress at every state. In their present form, the missing statements are reformulations of comparable strength to the conjecture.
